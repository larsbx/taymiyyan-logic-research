import HanbaliFormalKernel
import Usul.Cat.Factor
import Usul.Qiyas

/-! Source-reviewed finite particular cases and a conditional extensional
consistency check; no epistemological equivalence theorem is asserted. -/
namespace Hanbali.TaymiyyanLogic

structure Particular (α β : Type) where
  act : α
  ruling : β
  source : Hanbali.SourceRef
  status : Hanbali.EvidenceStatus

def allAttested {α β : Type} : List (Particular α β) → Bool
  | [] => true
  | a :: as =>
    Hanbali.candidateAttested (⟨(), a.source, a.status⟩ : Hanbali.Candidate Unit) &&
      allAttested as

def observed {α β : Type} (rows : List (Particular α β)) :
    Usul.Qiyas.Known α β :=
  rows.map fun p => (p.act, p.ruling)

def ready {α β : Type} (coverage : Hanbali.Coverage)
    (rows : List (Particular α β)) : Bool :=
  match coverage with
  | .incomplete => false
  | .certified =>
    match rows with
    | [] => false
    | _ :: _ => allAttested rows

/-- This checks factor consistency on the admitted finite observations, not that
a property is a true or exhaustive cause of the ruling. -/
def reviewedFactorCheck {α F β : Type} [DecidableEq F] [DecidableEq β]
    (coverage : Hanbali.Coverage) (e : α → F)
    (rows : List (Particular α β)) : Option Bool :=
  if ready coverage rows then some (Usul.Cat.factorsOnB e (observed rows)) else none

theorem incomplete_withheld {α F β : Type} [DecidableEq F] [DecidableEq β]
    (e : α → F) (rows : List (Particular α β)) :
    reviewedFactorCheck .incomplete e rows = none := rfl

theorem empty_withheld {α F β : Type} [DecidableEq F] [DecidableEq β]
    (e : α → F) :
    reviewedFactorCheck .certified e ([] : List (Particular α β)) = none := rfl

theorem contested_head_withheld {α F β : Type} [DecidableEq F] [DecidableEq β]
    (e : α → F) (a : Particular α β) (as : List (Particular α β))
    (h : a.status = .contested) :
    reviewedFactorCheck .certified e (a :: as) = none := by
  simp [reviewedFactorCheck, ready, allAttested, Hanbali.candidateAttested, h]

theorem positive_sound_on_observations {α F β : Type} [DecidableEq F] [DecidableEq β]
    (coverage : Hanbali.Coverage) (e : α → F) (rows : List (Particular α β))
    (h : reviewedFactorCheck coverage e rows = some true) :
    Usul.Cat.FactorsOn e (observed rows) := by
  unfold reviewedFactorCheck at h
  split at h
  · exact Usul.Cat.factorsOnB_iff.mp (Option.some.inj h)
  · simp at h

/-- Reuse the exact upstream counterexample: two features fit every observed row
but disagree at a new case. Finite observational agreement is not identification. -/
theorem finite_fit_not_unique :
    ∃ (known : Usul.Qiyas.Known Nat Bool) (w₁ w₂ : Usul.Qiyas.Wasf Nat) (far : Nat),
      Usul.Qiyas.dawaran w₁ true known = true ∧
      Usul.Qiyas.dawaran w₂ true known = true ∧ w₁ far ≠ w₂ far :=
  Usul.Qiyas.dawaran_not_unique

#print axioms incomplete_withheld
#print axioms positive_sound_on_observations
#print axioms finite_fit_not_unique


-- Synthetic particular cases, not legal rulings.
private def sampleRef : Hanbali.SourceRef :=
  ⟨1, List.replicate 32 0, 100, 8, 12, List.replicate 32 0⟩
private def a : Particular Nat Bool := ⟨0, true, sampleRef, .attested⟩
private def b : Particular Nat Bool := ⟨1, false, sampleRef, .attested⟩
example : reviewedFactorCheck .certified (fun n : Nat => n % 2) [a, b] =
    some true := by decide
example : reviewedFactorCheck .certified (fun _ : Nat => 0) [a, b] =
    some false := by decide
example : reviewedFactorCheck .incomplete (fun n : Nat => n % 2) [a, b] =
    none := by decide
example : reviewedFactorCheck .certified (fun n : Nat => n % 2)
    [a, { b with source := { sampleRef with passageEnd := 101 } }] = none := by decide
example : reviewedFactorCheck .certified (fun n : Nat => n % 2)
    [a, { b with status := .contested }] = none := by decide

end Hanbali.TaymiyyanLogic
