/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:55:34 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Systems
public import CatLib.GroupTheory.LagrangianExtension.SignPower

/-! # Cyclic swap cohomology in character coordinates -/
@[expose] public section
noncomputable section
namespace CatLib.SelfDualExt
open SwapCohomology Multiplicative
universe u
variable {A B k : Type u} [CommGroup A] [CommGroup B] [Field k]
set_option backward.isDefEq.respectTransparency false
variable [IsAlgClosed k] [CharZero k] [Finite B] [Finite A]

local instance finiteHom : Finite (B →* kˣ) :=
  Finite.of_equiv B (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B k).some.symm.toEquiv

local instance finiteChars : Finite (Characters k B) :=
  Finite.of_equiv (B →* kˣ) Additive.ofMul

variable [IsCyclic B] [IsCyclic A]

theorem has_generator (k B : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [CommGroup B] [Finite B] [IsCyclic B] :
    ∃ χ : B →* kˣ, ∀ x, x ∈ Subgroup.zpowers χ := by
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B k).some
  have : IsCyclic (B →* kˣ) := isCyclic_of_injective e.toMonoidHom e.injective
  exact IsCyclic.exists_generator

abbrev gen (k B : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [CommGroup B] [Finite B] [IsCyclic B] := (has_generator k B).choose

theorem gen_spec : ∀ x : Characters k B, x ∈ AddSubgroup.zmultiples (Additive.ofMul (gen k B)) := by
  intro x
  obtain ⟨n,e⟩ := Subgroup.mem_zpowers_iff.mp ((has_generator k B).choose_spec x.toMul)
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n,congrArg Additive.ofMul e⟩

def cyclicSwap (k B : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [CommGroup B] [Finite B] [IsCyclic B] :
    Multiplicative (torsion (Characters k B)) ≃* Multiplicative (H (Characters k B)) :=
  (generator (gen_spec (k := k) (B := B))).toMultiplicative

set_option maxHeartbeats 650000 in
theorem cyclicSwap_map (f : A →* B) (s : ℕ) (hs : (gen k B).comp f = gen k A ^ s)
    (x : Multiplicative (torsion (Characters k B)))
    (y : Multiplicative (torsion (Characters k A)))
    (e : y.toAdd.val.toMul = (x.toAdd.val.toMul.comp f) ^ s) :
    (swapSystem k).map f (cyclicSwap k B x) = cyclicSwap k A y := by
  have h : dualMap k f (Additive.ofMul (gen k B)) = (s : ℤ) • Additive.ofMul (gen k A) := by
    rw [← ofMul_zpow,zpow_natCast]
    exact congrArg Additive.ofMul hs
  have d : y.toAdd.val = (s : ℤ) • dualMap k f x.toAdd.val := by
    apply Additive.toMul.injective
    rw [toMul_zsmul,zpow_natCast]
    exact e
  have t := generator_map (B := Characters k B) (D := Characters k A)
    (g := Additive.ofMul (gen k B)) (d := Additive.ofMul (gen k A))
    (hg := gen_spec (k := k) (B := B)) (hd := gen_spec (k := k) (B := A))
    (dualMap k f) (s : ℤ) h x.toAdd y.toAdd d
  exact congrArg ofAdd t

def torsion_modTwo (L : Type*) [AddCommGroup L] [Finite L] [IsAddCyclic L] :
    torsion L ≃+ modTwo L := by
  have : IsAddCyclic (modTwo L) := isAddCyclic_of_surjective
    (QuotientAddGroup.mk' (twice L).range) QuotientAddGroup.mk_surjective
  exact addEquivOfAddCyclicCardEq (torsion_card L)

def cyclicCompare (k B : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [CommGroup B] [Finite B] [IsCyclic B] :
    (trivialSystem k).obj B ≃* (swapSystem k).obj B := by
  have : IsAddCyclic (Characters k B) := ⟨_,gen_spec⟩
  exact (torsion_modTwo (Characters k B)).symm.toMultiplicative.trans (cyclicSwap k B)

/-- Pointwise only. Reduction C₄ → C₂ precludes a natural choice. -/
def pointwise (k B : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [CommGroup B] [Finite B] :
    modTwo (Characters k B) ≃+ H (Characters k B) :=
  (AdditiveInvariant.compare (trivialSystem k) (swapSystem k) (fun G _ _ _ => cyclicCompare k G) B).toAdditive

end CatLib.SelfDualExt
