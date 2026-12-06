import Mathlib
import ChallengeDeps
import Submission.Codes
import Submission.Prog
import Submission.Passes

/-!
# Cells and registers of the Savitch machine

A frame is a block of `m` cells (one per row of the code).  The register file carries the control
state of the pure program (`pc`, `fa`, `fe`) and scratch data.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes

universe u
variable {α : Type u} [Fintype α]

instance : Fintype Move := ⟨{Move.left, Move.stay, Move.right}, by intro x; cases x <;> simp⟩

/-- The blank row. -/
def blankSig (M : ReadOnlyInputNTM α) : Sig M := (false, M.blank, false, none)

instance instFintypeStepChoice (M : ReadOnlyInputNTM α) : Fintype (StepChoice M.State M.WorkSym) :=
  Fintype.ofEquiv (M.State × M.WorkSym × Move × Move)
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun c => (c.nextState, c.write, c.inputMove, c.workMove)
      left_inv := fun _ => rfl
      right_inv := fun c => by cases c; rfl }

-- Registers of the transition scan: everything the single pass over the rows of `u` and `v`
-- accumulates (see `EdgeMath`).
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
structure ScanF1 where
  mE : Bool := true
  mS : Bool := true
  mI : Bool := true
  mD : Bool := true
  cI : Bool := true
  cD : Bool := true
  deriving DecidableEq, Fintype

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
structure ScanF2 where
  kS : Bool := true
  kR : Bool := true
  kL : Bool := true
  pu : Bool := false
  pv : Bool := false
  u0 : Bool := false
  s0 : Bool := false
  deriving DecidableEq, Fintype

structure ScanSt (M : ReadOnlyInputNTM α) where
  a : Option (Fin (Fintype.card α)) := none
  rq : Option M.State := none
  rg : M.WorkSym := M.blank
  ok : StepChoice M.State M.WorkSym → Bool := fun _ => true
  f1 : ScanF1 := {}
  f2 : ScanF2 := {}

def ScanSt.equiv (M : ReadOnlyInputNTM α) : ScanSt M ≃
    (Option (Fin (Fintype.card α)) × Option M.State × M.WorkSym × (StepChoice M.State M.WorkSym → Bool) × ScanF1 × ScanF2) where
  toFun c := (c.a, c.rq, c.rg, c.ok, c.f1, c.f2)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv x := rfl

instance instFintypeScanSt (M : ReadOnlyInputNTM α) : Fintype (ScanSt M) :=
  Fintype.ofEquiv _ (ScanSt.equiv M).symm

noncomputable instance instDecEqScanSt (M : ReadOnlyInputNTM α) : DecidableEq (ScanSt M) :=
  Classical.decEq _

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
structure Cell (M : ReadOnlyInputNTM α) where
  used : Bool := false
  first : Bool := false
  root : Bool := false
  u : Sig M := blankSig M
  v : Sig M := blankSig M
  z : Sig M := blankSig M
  side : Bool := false
  rho : Bool := false
  w : Sig M := blankSig M
  pm : Bool := false
  deriving DecidableEq, Fintype

noncomputable section

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
structure Reg (M : ReadOnlyInputNTM α) where
  pc : Submission.Prog.PC := .call
  fa : Bool := false
  fe : Bool := false
  cc : Cell M := {}
  c0 : Bool := false
  lastB : Bool := false
  b1 : Bool := false
  b2 : Bool := false
  sc : ScanSt M := {}
  deriving DecidableEq, Fintype

end

end Submission.Tape
