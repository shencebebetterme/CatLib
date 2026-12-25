/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:34:05 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Gauge
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Units


/-! # Outer automorphisms of a bialgebra and its underlying algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Outer
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H

variable (k H)

/-- The group of bialgebra automorphisms, realized inside algebra automorphisms. -/
def bialgebraAut : Subgroup (H ≃ₐ[k] H) where
  carrier := Set.range (BialgEquiv.toAlgEquiv : (H ≃ₐc[k] H) → (H ≃ₐ[k] H))
  one_mem' := ⟨BialgEquiv.refl k H, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨e,rfl⟩ ⟨f,rfl⟩
    exact ⟨f.trans e,rfl⟩
  inv_mem' := by
    rintro _ ⟨e,rfl⟩
    exact ⟨e.symm,rfl⟩

/-- All inner algebra automorphisms. -/
abbrev inner : Subgroup (H ≃ₐ[k] H) := (conjugation k H).range

/-- Restrict the conjugating units to the invertible grouplikes. -/
def innerGroupLikes : Subgroup (H ≃ₐ[k] H) :=
  ((conjugation k H).comp (groupLikes k H).subtype).range

/-- Conjugations by grouplike elements, viewed as bialgebra automorphisms. -/
def biInner : Subgroup (bialgebraAut k H) :=
  (innerGroupLikes k H).comap (bialgebraAut k H).subtype

variable {k H}

theorem conj_inner (e : H ≃ₐ[k] H) (a : Hˣ) :
    e * innerAut k a * e⁻¹ = innerAut k (Units.map e.toAlgHom.toMonoidHom a) := by
  apply AlgEquiv.ext
  intro b
  change e.toAlgHom (innerAut k a (e.symm b)) = _
  rw [map_inner]
  exact congrArg (innerAut k _) (e.apply_symm_apply b)

instance inner_normal : (inner k H).Normal where
  conj_mem := by
    rintro _ ⟨a,rfl⟩ e
    exact ⟨_,(conj_inner e a).symm⟩

instance biInner_normal : (biInner k H).Normal where
  conj_mem := by
    rintro f ⟨a,ha⟩ e
    change innerAut k a.val = f.val at ha
    obtain ⟨p,hp⟩ := e.property
    have t : IsGroupLikeElem k (e.val a.val.val) := by
      rw [← hp]
      exact IsGroupLikeElem.map p a.property
    refine ⟨⟨Units.map e.val.toAlgHom.toMonoidHom a.val,t⟩,?_⟩
    change _ = e.val * f.val * e.val⁻¹
    rw [← ha]
    exact (conj_inner e.val a.val).symm

variable (k H)

abbrev AlgebraOuter := (H ≃ₐ[k] H) ⧸ inner k H
abbrev BialgebraOuter := bialgebraAut k H ⧸ biInner k H

/-- Forget preservation of the coproduct and counit. -/
def out : BialgebraOuter k H →* AlgebraOuter k H :=
  QuotientGroup.map _ _ (bialgebraAut k H).subtype (by
    rintro _ ⟨a,h⟩
    exact ⟨a.val,h⟩)

/-- Units inducing bialgebra automorphisms under conjugation. -/
def lifts : Subgroup Hˣ := (bialgebraAut k H).comap (conjugation k H)

def ad : lifts k H →* bialgebraAut k H :=
  ((conjugation k H).comp (lifts k H).subtype).codRestrict (bialgebraAut k H) (fun a => a.property)

/-- Map conjugating units into the outer bialgebra automorphism group. -/
def project : lifts k H →* BialgebraOuter k H :=
  (QuotientGroup.mk' (biInner k H)).comp (ad k H)

theorem project_range : (project k H).range = (out k H).ker := by
  ext z
  induction z using QuotientGroup.induction_on with | _ e =>
  rw [MonoidHom.mem_ker]
  change _ ↔ (QuotientGroup.mk e.val : AlgebraOuter k H) = 1
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨a,ha⟩
    change (QuotientGroup.mk (ad k H a) : BialgebraOuter k H) = _ at ha
    have t := congrArg (out k H) ha.symm
    exact (QuotientGroup.eq_one_iff _).mp (t.trans
      ((QuotientGroup.eq_one_iff _).mpr (show (ad k H a).val ∈ inner k H from ⟨a.val,rfl⟩)))
  · rintro ⟨a,ha⟩
    have h : a ∈ lifts k H := show conjugation k H a ∈ bialgebraAut k H from ha.symm ▸ e.property
    have q : ad k H ⟨a,h⟩ = e := Subtype.ext ha
    exact ⟨⟨a,h⟩, congrArg (QuotientGroup.mk (s := biInner k H)) q⟩

end CatLib.ModuleObjects.Diagonal.Bar.Outer
