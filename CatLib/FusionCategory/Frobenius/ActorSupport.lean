/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:54:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProjectedMinor

/-! # A common set of actors with no isolated contribution modulo the prime

At a missing output, each nonzero term of the projected character sum
requires another such term. All qualifying subcategories use the same
actor set. In particular each must contain a nonunit loop at that output.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
variable {V U L : Set (SimpleClass C)} {l : ℕ}

def ActorSupport (L U W : Set I) (l : ℕ) : Prop :=
  W ⊆ U ∧ fusionUnitClass ℂ ∈ W ∧ (∀ a, fusionDualClass ℂ a ∈ W ↔ a ∈ W) ∧
  ∀ (S : ClosedSimpleClasses ℂ C) (i x : I), Hit L (orbit (B) S.mem i) → x ∉ U →
    ∀ a ∈ W, S.mem a → ¬ l ∣ N a.rep i.rep x.rep →
      ∃ b ∈ W, S.mem b ∧ b ≠ a ∧ ¬ l ∣ N b.rep i.rep x.rep

theorem Test.actor_support (t : Test V l) (field : Residue.ProjectedField V l)
    (lower : L ⊆ V) (upper : V ⊆ U) : ∃ W, ActorSupport L U W l := by
  obtain ⟨F,f,fin,ch,χ,c,h⟩ := field
  let W := {a : I | χ a ≠ 0}
  refine ⟨W,fun a ha => upper (Classical.byContradiction fun out => ha (c.zero a out)),
    c.unit.trans_ne one_ne_zero,fun a => by simp [W,c.dual],?_⟩
  intro S i x hit out a keep mem active
  have z := t.projected_zero c h lower upper _ (ProjectedIdeal.column S i x hit out)
  let r (b : I) := if S.mem b then (N b.rep i.rep x.rep : ℤ) else 0
  change ∑ b, (r b : F) * χ b = 0 at z
  by_contra! alone
  rw [sum_eq_single_of_mem a (mem_univ _)] at z
  · rw [show r a = _ from ite_eq_left mem,Int.cast_natCast] at z
    exact active ((CharP.cast_eq_zero_iff F l _).mp ((mul_eq_zero.mp z).resolve_right keep))
  intro b _ ne
  by_cases nz : χ b ≠ 0
  · by_cases hb : S.mem b
    · rw [show r b = _ from ite_eq_left hb,Int.cast_natCast,
        (CharP.cast_eq_zero_iff F l _).mpr (alone b nz hb ne),zero_mul]
    simp [r,hb]
  rw [not_ne_iff.mp nz,mul_zero]

theorem ActorSupport.loop {W : Set I} (h : ActorSupport L U W l) (prime : l.Prime)
    (S : ClosedSimpleClasses ℂ C) (x : I) (hit : Hit L (orbit (B) S.mem x)) (out : x ∉ U) :
    ∃ a ∈ W, S.mem a ∧ a ≠ fusionUnitClass ℂ ∧ ¬ l ∣ N a.rep x.rep x.rep := by
  apply h.2.2.2 S x x hit out _ h.2.1 S.unit
  have e := congrArg (fun M : Matrix I I ℤ => M x x) (simpleFusionMatrix_unit (C := C) ℂ)
  simp only [Matrix.one_apply_eq] at e
  have one : N (fusionUnitClass ℂ).rep x.rep x.rep = 1 := by
    exact_mod_cast (show (N (fusionUnitClass ℂ).rep x.rep x.rep : ℤ) = 1 from e)
  rw [one]
  exact prime.not_dvd_one

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
variable (p : PivotalStructure C) (hs : p.IsSpherical)
include hs

/-- Each possible nonunit loop can be eliminated using its own
subcategory and its own input. The output is the target throughout. -/
theorem of_isolated_loops (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (lower : L ⊆ Certified s) (upper : bad C x ⊆ U) (out : x ∉ U)
    (S : ClosedSimpleClasses ℂ C) (hit : Hit L (orbit (B) S.mem x))
    (isolate : ∀ a ∈ U, S.mem a → a ≠ fusionUnitClass ℂ → N a.rep x.rep x.rep ≠ 0 →
      ∃ (R : ClosedSimpleClasses ℂ C) (i : I), Hit L (orbit (B) R.mem i) ∧ R.mem a ∧
        N a.rep i.rep x.rep ∣ N a.rep x.rep x.rep ∧
        ∀ b ∈ U, R.mem b → b ≠ a → N b.rep i.rep x.rep = 0) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,hx,joint,_,field,Q,k⟩ := Residue.projected_joint p hs s x fail
  have keep : Certified s ⊆ V := fun i hi => Classical.byContradiction fun miss => k.miss miss hi
  obtain ⟨W,w⟩ := joint.prime.actor_support field (lower.trans keep) ((k.separates x hx).trans upper)
  obtain ⟨a,ha,mem,ne,nz⟩ := w.loop joint.prime.prime S x hit out
  obtain ⟨R,i,ri,ra,div,only⟩ := isolate a (w.1 ha) mem ne (fun e => nz (e ▸ dvd_zero _))
  obtain ⟨b,hb,rb,diff,active⟩ := w.2.2.2 R i x ri out a ha ra (fun d => nz (dvd_trans d div))
  exact active (by rw [only b (w.1 hb) rb diff]; exact dvd_zero _)

end PrimeOrbit
end CatLib.Frobenius.Tower
