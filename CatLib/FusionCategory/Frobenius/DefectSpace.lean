/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:17:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShortDefect

/-! # A dimension bound for the kernel of restriction to all faces -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.Defect
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r


def invisible : Submodule ℂ (H1 B) :=
  ⨅ f : OrderedFace n S, LinearMap.ker (restrictH1 B (f.cut r).subtype)

theorem invisible_iff (b : cocycles₁ B) : H1π B b ∈ invisible B ↔ Local B b := by
  unfold invisible Local
  simp only [Submodule.mem_iInf,LinearMap.mem_ker,trivialAlong_iff]
  apply forall_congr'
  intro f
  rw [restrictH1_apply]

/-- Retain a primitive on the first branch as part of the data. -/
def pairs (i : S) : Submodule ℂ (cocycles₁ B × B) where
  carrier := {p | H1π B p.1 ∈ invisible B ∧ Primitive B i p.1 p.2}
  zero_mem' := by
    refine ⟨by simp,fun a c _ _ => ?_⟩
    change B.ρ _ 0 - 0 = 0
    simp
  add_mem' := by
    rintro ⟨b,x⟩ ⟨d,y⟩ ⟨hb,hx⟩ ⟨hd,hy⟩
    refine ⟨by simpa only [Prod.fst_add,map_add] using (invisible B).add_mem hb hd,?_⟩
    intro a c u v
    change B.ρ _ (x+y) - (x+y) = b (T a c) + d (T a c)
    rw [map_add,← hx a c u v,← hy a c u v]
    abel
  smul_mem' := by
    rintro t ⟨b,x⟩ ⟨hb,hx⟩
    refine ⟨by simpa only [Prod.smul_fst,map_smul] using (invisible B).smul_mem t hb,?_⟩
    intro a c u v
    change B.ρ _ (t • x) - t • x = t • b (T a c)
    rw [map_smul,← hx a c u v,smul_sub]

def forget (i : S) : pairs B i →ₗ[ℂ] invisible B where
  toFun p := ⟨H1π B p.val.1,p.property.1⟩
  map_add' _ _ := Subtype.ext (map_add (H1π B).hom _ _)
  map_smul' _ _ := Subtype.ext (map_smul (H1π B).hom _ _)

variable (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
include ok size in
theorem onto (i : S) : Function.Surjective (forget B i) := by
  rintro ⟨x,hx⟩
  obtain ⟨b,rfl⟩ := H1π_onto B x
  obtain ⟨v,hv⟩ := ((invisible_iff B b).mp hx).primitive ok size i
  exact ⟨⟨(b,v),hx,hv⟩,rfl⟩

def residual (i j : S) : pairs B i →ₗ[ℂ] B where
  toFun p := p.val.1 (T i j) - changeMap B i j p.val.2
  map_add' p q := by
    change _ + _ - changeMap B i j (p.val.2 + q.val.2) = _ - _ + (_ - _)
    rw [map_add]
    exact add_sub_add_comm _ _ _ _
  map_smul' t p := by
    change t • _ - changeMap B i j (t • p.val.2) = t • (_ - _)
    rw [map_smul,smul_sub]
    rfl

variable [FiniteDimensional ℂ B] (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    {i m j : S} (im : Gap i m) (mj : Gap m j)
include ok size hr irr im mj

/-- The invisible classes and the freedom of changing a local primitive
fit simultaneously in an intersection of ordinary matrix images. -/
theorem embedding :
    ∃ L : (invisible B × ambiguity B i j) →ₗ[ℂ] possible B i j, Function.Injective L := by
  obtain ⟨s,hs⟩ := (forget B i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (onto B ok size i))
  let E := invisible B × ambiguity B i j
  let L : E →ₗ[ℂ] B := ((residual B i j).comp s).comp (LinearMap.fst ℂ _ _) +
    (ambiguity B i j).subtype.comp (LinearMap.snd ℂ _ _)
  have inP (p : E) : L p ∈ possible B i j := by
    apply (possible B i j).add_mem _ (ambiguity_le B i j p.2.property)
    exact (s p.1).property.2.mem_possible ok size
      ((invisible_iff B _).mp (s p.1).property.1) j
  refine ⟨L.codRestrict _ inP,(injective_iff_map_eq_zero _).mpr ?_⟩
  rintro ⟨x,y⟩ h
  have e : residual B i j (s x) + y.val = 0 := congrArg Subtype.val h
  have mem : residual B i j (s x) ∈ ambiguity B i j := by
    rw [eq_neg_of_add_eq_zero_left e]
    exact (ambiguity B i j).neg_mem y.property
  have hx : x = 0 := by
    rw [← show forget B i (s x) = x from LinearMap.congr_fun hs x]
    apply Subtype.ext
    exact ((s x).property.2.test ok size hr irr im mj
      ((invisible_iff B _).mp (s x).property.1)).mp mem
  subst x
  rw [map_zero,map_zero,zero_add] at e
  exact Prod.ext rfl (Subtype.ext e)

theorem dimension :
    finrank ℂ (invisible B) + finrank ℂ (ambiguity B i j) ≤ finrank ℂ (possible B i j) := by
  obtain ⟨L,hL⟩ := embedding B ok size hr irr im mj
  let t : invisible B →ₗ[ℂ] possible B i j := L.comp (LinearMap.inl ℂ _ _)
  have ht : Function.Injective t := fun _ _ e => congrArg Prod.fst (hL e)
  let := FiniteDimensional.of_injective t ht
  have le := LinearMap.finrank_le_finrank_of_injective hL
  rw [finrank_prod] at le
  exact le

end CatLib.Frobenius.External.Chord.Defect
