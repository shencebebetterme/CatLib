/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:38:38 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Exact
public import CatLib.GroupTheory.LagrangianExtension.Counterexample

/-! # The forgetful cokernel in the embedded variable -/
@[expose] public section
noncomputable section
namespace CatLib.LagrangianExtension
open SelfDualExt SwapCohomology Additive
universe u
variable {A B k : Type u} [CommGroup A] [CommGroup B] [Field k] [IsAlgClosed k]
  [CharZero k] [Finite B] [Finite A]
open Multiplicative

variable {D E : Type u} [AddCommGroup D] [AddCommGroup E] [Finite D] [Finite E]

abbrev Dual (k D : Type u) [Field k] [AddCommGroup D] := Multiplicative D →* kˣ

local instance finiteDual : Finite (Dual k D) :=
  Finite.of_equiv _ (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (Multiplicative D) k).some.symm.toEquiv

def transpose (k : Type u) [Field k] (f : D →+ E) : Dual k E →* Dual k D :=
  MonoidHom.mk' (fun χ : Dual k E => χ.comp f.toMultiplicative) fun _ _ => rfl

def bidual (k D : Type u) [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup D] [Finite D] :
    D ≃+ Characters k (Dual k D) :=
  (CommGroup.monoidHomMonoidHomEquiv (Multiplicative D) k).symm.toAdditive

def modTwoEquiv (e : D ≃+ E) : modTwo D ≃+ modTwo E where
  toFun := modTwoMap e.toAddMonoidHom
  invFun := modTwoMap e.symm.toAddMonoidHom
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with | _ d =>
    exact congrArg (QuotientAddGroup.mk (s := (twice D).range)) (e.symm_apply_apply d)
  right_inv x := by
    induction x using QuotientAddGroup.induction_on with | _ d =>
    exact congrArg (QuotientAddGroup.mk (s := (twice E).range)) (e.apply_symm_apply d)
  map_add' := map_add _

/-- D is the embedded group, denoted B in §3.4. -/
abbrev MarkedCoker (k D : Type u) [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup D]
    [Finite D] := Additive (Coker k (Dual k D))

def markedMap (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (f : D →+ E) :
    MarkedCoker k D →+ MarkedCoker k E :=
  (cokerMap (transpose k f)).toAdditive

def markedEquiv (k D : Type u) [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup D]
    [Finite D] : modTwo D ≃+ MarkedCoker k D :=
  (modTwoEquiv (bidual k D)).trans (cokerEquiv k (Dual k D)).symm

theorem marked_natural (f : D →+ E) (x : modTwo D) :
    markedMap k f (markedEquiv k D x) = markedEquiv k E (modTwoMap f x) := by
  apply (cokerEquiv k (Dual k E)).injective
  change cokerEquiv k (Dual k E) (ofMul (cokerMap (transpose k f) _)) = _
  rw [coker_natural]
  simp only [markedEquiv,AddEquiv.trans_apply,ofMul_toMul,AddEquiv.apply_symm_apply]
  induction x using QuotientAddGroup.induction_on with | _ d => rfl

set_option maxHeartbeats 600000 in
/-- Lemma 3.4.6 fails on the projection C₄ → C₂ for any pair of isomorphisms. -/
theorem coker_counterexample {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (e : MarkedCoker k (ZMod 4) ≃+ H (ZMod 4)) (d : MarkedCoker k (ZMod 2) ≃+ H (ZMod 2)) :
    ∃ x, d (markedMap k reduction x) ≠ induced reduction (e x) := by
  obtain ⟨x,h⟩ := no_natural_modTwo ((markedEquiv k (ZMod 4)).trans e)
    ((markedEquiv k (ZMod 2)).trans d)
  refine ⟨markedEquiv k (ZMod 4) x,?_⟩
  rw [marked_natural (k := k) reduction x]
  exact h

end CatLib.LagrangianExtension
