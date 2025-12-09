//===-- Cpu0RegisterInfo.cpp - CPU0 Register Information -== --------------===//
//
//                     The LLVM Compiler Infrastructure
//
// This file is distributed under the University of Illinois Open Source
// License. See LICENSE.TXT for details.
//
//===----------------------------------------------------------------------===//
//
// This file contains the CPU0 implementation of the TargetRegisterInfo class.
//
//===----------------------------------------------------------------------===//

#define DEBUG_TYPE "cpu0-reg-info"

#include "Cpu0RegisterInfo.h"

#include "Cpu0.h"
#include "Cpu0Subtarget.h"
#include "Cpu0MachineFunction.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/Type.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/Debug.h"
#include "llvm/Support/ErrorHandling.h"
#include "llvm/Support/raw_ostream.h"

#define GET_REGINFO_TARGET_DESC
#include "Cpu0GenRegisterInfo.inc"

using namespace llvm;

Cpu0RegisterInfo::Cpu0RegisterInfo(const Cpu0Subtarget &ST)
  : Cpu0GenRegisterInfo(Cpu0::LR), Subtarget(ST) {}

//===----------------------------------------------------------------------===//
// Callee Saved Registers methods
//===----------------------------------------------------------------------===//
/// Cpu0 Callee Saved Registers
// In Cpu0CallConv.td,
// def CSR_O32 : CalleeSavedRegs<(add LR, FP,
//                                   (sequence "S%u", 2, 0))>;
// llc create CSR_O32_SaveList and CSR_O32_RegMask from above defined.
const MCPhysReg *
Cpu0RegisterInfo::getCalleeSavedRegs(const MachineFunction *MF) const {
  return CSR_O32_SaveList;
}

const uint32_t *
Cpu0RegisterInfo::getCallPreservedMask(const MachineFunction &MF,
                                       CallingConv::ID) const {
  return CSR_O32_RegMask;
}

// pure virtual method
//@getReservedRegs {
BitVector Cpu0RegisterInfo::
getReservedRegs(const MachineFunction &MF) const {
//@getReservedRegs body {
  static const uint16_t ReservedCPURegs[] = {
    Cpu0::ZERO, Cpu0::AT, Cpu0::SP, Cpu0::LR, /*Cpu0::SW, */Cpu0::PC
  };
  BitVector Reserved(getNumRegs());

// MCPhysReg R
  for (auto R : ReservedCPURegs)
    Reserved.set(R);

  // Reserve FP if this function should have a dedicated frame pointer register.
  if (MF.getSubtarget().getFrameLowering()->hasFP(MF)) {
    Reserved.set(Cpu0::FP);
  }

#ifdef ENABLE_GPRESTORE //1
  const Cpu0FunctionInfo *Cpu0FI = MF.getInfo<Cpu0FunctionInfo>();
  // Reserve GP if globalBaseRegFixed()
  if (Cpu0FI->globalBaseRegFixed())
#endif
    Reserved.set(Cpu0::GP);

  return Reserved;
}

// (这里是你文件中的其他代码)
// ...

//@eliminateFrameIndex {
//- If no eliminateFrameIndex(), it will hang on run.
// pure virtual method
// FrameIndex represent objects inside a abstract stack.
// We must replace FrameIndex with an stack/frame pointer
// direct reference.
bool Cpu0RegisterInfo::
eliminateFrameIndex(MachineBasicBlock::iterator II, int SPAdj,
                      unsigned FIOperandNum, RegScavenger *RS) const {
  MachineInstr &MI = *II;
  MachineFunction &MF = *MI.getParent()->getParent();
  MachineFrameInfo &MFI = MF.getFrameInfo();
  Cpu0FunctionInfo *Cpu0FI = MF.getInfo<Cpu0FunctionInfo>();

  // ------------------ 【修复 1】: 使用 FIOperandNum ------------------
  // 错误的代码：
  // unsigned i = 0;
  // while (!MI.getOperand(i).isFI()) {
  //   ++i;
  //   assert(i < MI.getNumOperands() &&
  //          "Instr doesn't have FrameIndex operand!");
  // }
  //
  // 正确的代码：
  unsigned i = FIOperandNum;
  assert(MI.getOperand(i).isFI() && "Invalid FIOperandNum");
  // -----------------------------------------------------------------

  LLVM_DEBUG(errs() << "\nFunction : " << MF.getFunction().getName() << "\n";
             errs() << "<--------->\n" << MI);

  int FrameIndex = MI.getOperand(i).getIndex();
  uint64_t stackSize = MF.getFrameInfo().getStackSize();
  int64_t spOffset = MF.getFrameInfo().getObjectOffset(FrameIndex);

  LLVM_DEBUG(errs() << "FrameIndex : " << FrameIndex << "\n"
                    << "spOffset    : " << spOffset << "\n"
                    << "stackSize   : " << stackSize << "\n");

  const std::vector<CalleeSavedInfo> &CSI = MFI.getCalleeSavedInfo();
  int MinCSFI = 0;
  int MaxCSFI = -1;

  if (CSI.size()) {
    MinCSFI = CSI[0].getFrameIdx();
    MaxCSFI = CSI[CSI.size() - 1].getFrameIdx();
  }

  // The following stack frame objects are always referenced relative to $sp:
  //  1. Outgoing arguments.
  //  2. Pointer to dynamically allocated stack space.
  //  3. Locations for callee-saved registers.
  // Everything else is referenced relative to whatever register
  // getFrameRegister() returns.
  unsigned FrameReg;

  if (Cpu0FI->isOutArgFI(FrameIndex) || Cpu0FI->isDynAllocFI(FrameIndex) ||
      (FrameIndex >= MinCSFI && FrameIndex <= MaxCSFI))
    FrameReg = Cpu0::SP;
  else
    FrameReg = getFrameRegister(MF);

  // Calculate final offset.
  // - There is no need to change the offset if the frame object is one of the
  //   following: an outgoing argument, pointer to a dynamically allocated
  //   stack space or a $gp restore location,
  // - If the frame object is any of the following, its offset must be adjusted
  //   by adding the size of the stack:
  //   incoming argument, callee-saved register location or local variable.
  int64_t Offset;
#ifdef ENABLE_GPRESTORE //2
  if (Cpu0FI->isOutArgFI(FrameIndex) || Cpu0FI->isGPFI(FrameIndex) ||
      Cpu0FI->isDynAllocFI(FrameIndex))
    Offset = spOffset;
  else
#endif
    Offset = spOffset + (int64_t)stackSize;

  // ------------------ 【修复 2】: 安全地处理偏移量 ------------------
  // 错误的代码：
  // Offset    += MI.getOperand(i+1).getImm();
  //
  // LLVM_DEBUG(errs() << "Offset      : " << Offset << "\n" << "<--------->\n");
  //
  // // If MI is not a debug value, make sure Offset fits in the 16-bit immediate
  // // field.
  // if (!MI.isDebugValue() && !isInt<16>(Offset)) {
  //   ... (assert)
  // }
  //
  // 正确的代码：
  if (!MI.isDebugValue()) {
    // 1. 只有非 debug 指令（如 LD/ST）才需要加上指令中的立即数
    //    DBG_VALUE 指令会跳过这里，避免在 Metadata 上调用 getImm()
    Offset += MI.getOperand(i+1).getImm();

    LLVM_DEBUG(errs() << "Offset (real instr): " << Offset << "\n" << "<--------->\n");

    // 2. 偏移量检查也只针对非 debug 指令
    if (!isInt<16>(Offset)) {
      errs() << "!!!ERROR!!! Not support large frame over 16-bit at this point.\n"
             << "Though CH3_5 support it."
             << "Reference: "
                "http://jonathan2251.github.io/lbd/backendstructure.html#large-stack\n"
             << "However the CH9_3, dynamic-stack-allocation-support bring instruction "
                "move $fp, $sp that make it complicated in coding against the tutoral "
                "purpose of Cpu0.\n"
             << "Reference: "
                "http://jonathan2251.github.io/lbd/funccall.html#dynamic-stack-allocation-support\n";
      assert(0 && "(!MI.isDebugValue() && !isInt<16>(Offset))");
    }
  } else {
    LLVM_DEBUG(errs() << "Offset (debug val): " << Offset << "\n" << "<--------->\n");
  }
  // -------------------------------------------------------------------

  MI.getOperand(i).ChangeToRegister(FrameReg, false);
  MI.getOperand(i+1).ChangeToImmediate(Offset);

  // ------------------ 【修复 3】: 添加 return 语句 ------------------
  // 你的函数签名是 bool ...，必须返回一个值。
  // 返回 false 告诉 LLVM Pass：这条指令已经被你修改了，不要删除它。
  return false;
}
//}


bool
Cpu0RegisterInfo::requiresRegisterScavenging(const MachineFunction &MF) const {
  return true;
}

bool
Cpu0RegisterInfo::trackLivenessAfterRegAlloc(const MachineFunction &MF) const {
  return true;
}

// pure virtual method
Register Cpu0RegisterInfo::
getFrameRegister(const MachineFunction &MF) const {
  const TargetFrameLowering *TFI = MF.getSubtarget().getFrameLowering();
  return TFI->hasFP(MF) ? (Cpu0::FP) :
                          (Cpu0::SP);
}

