/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:59:11 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleDuality
public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-! # The two eigenvalues of the self-crossing from the ribbon data -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open CategoryTheory MonoidalCategory TensorLink
open scoped Classical
set_option maxHeartbeats 450000
variable {r : ℕ}
local notation "J" => Fin (r+1)
open Category Limits MonoidalPreadditive
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C]
open FusionCenter
set_option backward.isDefEq.respectTransparency false

structure Alcove (k : Type) [Field k] [IsAlgClosed k] (r : ℕ) (C : Type*) [Category.{0} C]
    [FusionCategory k C] where
  label : Fin (r+1) ≃ SimpleClass C
  zero : label 0 = fusionUnitClass k
  rule : ∀ i j, fusionMultiplicity k (label i).rep (label (Fin.last r)).rep
    (label j).rep = step i j

namespace Alcove
section
variable [FusionCategory k C] (A : Alcove k r C)

/-- The tadpole data of any realization of the odd-level even fusion table. -/
def ofTable {ℓ : ℕ} (odd : ℓ % 2 = 1) (e : Fin (ℓ/2+1) ≃ SimpleClass C)
    (h : categoryTable k e = evenTable ℓ) : Alcove k (ℓ/2) C where
  label := e
  zero := ((evenTable_laws ℓ).simple_labels k e h).1
  rule i j := by
    change categoryTable k e i (Fin.last _) j = _
    rw [h,even_top odd]

abbrev top := A.label (Fin.last r)
abbrev gen := A.top.rep
def graph : Graph k r A.gen := ⟨A.label,A.zero,A.rule⟩

def unitLabel : (A.label 0).rep ≅ 𝟙_ C :=
  eqToIso (congrArg SimpleClass.rep A.zero) ≪≫ fusionUnitClassRepIso k

def labels : ChannelComparison.Labels (fun i => (A.label i).rep) :=
  ⟨A.label,fun _ => Iso.refl _⟩

def dual : A.gen ≅ (A.genᘁ : C) := by
  let := simple_rightDual k A.gen
  let E := (Linear.homCongr k A.unitLabel (Iso.refl (A.gen ⊗ A.gen))).trans
    ((tensorLeftHomLinearEquiv k (𝟙_ C) A.gen (A.genᘁ) A.gen).symm.trans
      (Linear.homCongr k (ρ_ (A.genᘁ : C)) (Iso.refl A.gen)))
  have d : Module.finrank k ((A.genᘁ : C) ⟶ A.gen) = 1 := by
    rw [← E.finrank_eq]
    exact (A.rule _ _).trans (by simp [step])
  have p := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.zero_lt_one.trans_eq d.symm)
  let := (isIso_iff_nonzero _).mpr p.choose_spec
  exact (asIso p.choose).symm


/-- The unit comparison of a functor equipped with isomorphisms on labels. -/
def unitIso {D : Type*} [Category.{0} D] [FusionCategory k D] (B : Alcove k r D)
    (F : C ⥤ D) (e : ∀ i, (B.label i).rep ≅ F.obj (A.label i).rep) :
    𝟙_ D ≅ F.obj (𝟙_ C) :=
  B.unitLabel.symm ≪≫ e 0 ≪≫ F.mapIso A.unitLabel

/-- A matched pair of edge systems makes the generator comparison self-dual. -/
theorem selfDualLink {D : Type*} [Category.{0} D] [FusionCategory k D] (B : Alcove k r D)
    [ExactPairing A.gen A.gen] [ExactPairing B.gen B.gen]
    (F : C ⥤ D) [F.Additive] [F.Linear k] (e : ∀ i, (B.label i).rep ≅ F.obj (A.label i).rep)
    {U : Edges A.graph} {V : Edges B.graph} (w : ∃ s, Matched U V s) :
    ∃ P : TensorLink F A.gen B.gen, P.Dual := by
  obtain ⟨s,w⟩ := w
  obtain ⟨P,l⟩ := U.link V F e s
  exact ⟨P,U.dual V F e s l w⟩

end

variable [BraidedFusionCategory k C] (A : Alcove k r C) (R : RibbonStructure C)

def eigen (j : J) : k := LinearMap.trace k _ (channelCrossing k R A.top (A.label j))

theorem scalar (j : J) :
    channelCrossing k R A.top (A.label j) = A.eigen R j • LinearMap.id := by
  let V := ((A.label j).rep ⟶ A.gen ⊗ A.gen)
  let L := channelCrossing k R A.top (A.label j)
  change L = (LinearMap.trace k V L) • LinearMap.id
  by_cases p : ∃ f : V, f ≠ 0
  · obtain ⟨f,hf⟩ := p
    have d : Module.finrank k V = step (Fin.last r) j := A.rule _ _
    have t : 0 < Module.finrank k V := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,hf⟩
    have one := d.trans (step_one ((d ▸ t : 0 < step (Fin.last r) j).ne'))
    have span := (finrank_eq_one_iff_of_nonzero' f hf).mp one
    obtain ⟨a,ha⟩ := span (L f)
    have eq : L = a • LinearMap.id := by
      ext g
      obtain ⟨b,rfl⟩ := span g
      rw [map_smul,← ha,LinearMap.smul_apply,LinearMap.id_apply,smul_comm]
    rw [eq,map_smul,LinearMap.trace_id,one,Nat.cast_one,smul_eq_mul,mul_one]
  · push Not at p
    ext f
    exact (p _).trans (p _).symm

theorem square (j : J) (z : step (Fin.last r) j ≠ 0) :
    A.eigen R j ^ 2 = twistScalar k R (A.label j) := by
  have h : Module.finrank k ((A.label j).rep ⟶ A.gen ⊗ A.gen) = 1 :=
    (A.rule _ _).trans (step_one z)
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.zero_lt_one.trans_eq h.symm)
  have w := channelCrossing_sq k R A.top (A.label j) f
  rw [A.scalar,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.smul_apply,LinearMap.id_apply,
    smul_smul,← sq] at w
  exact smul_left_injective k hf w

theorem absent (j : J) (z : step (Fin.last r) j = 0) : A.eigen R j = 0 := by
  have d : Module.finrank k ((A.label j).rep ⟶ A.gen ⊗ A.gen) = 0 := (A.rule _ _).trans z
  unfold eigen
  rw [A.scalar,map_smul,LinearMap.trace_id,d,Nat.cast_zero,smul_zero]

def second (h : 0 < r) : Fin (r+1) := ⟨1,by omega⟩

theorem top_channels (h : 0 < r) (i : J) :
    step (Fin.last r) i ≠ 0 ↔ i = 0 ∨ i = second h := by
  simp only [step, Fin.val_last, Fin.ext_iff, second, Fin.val_zero]
  split <;> omega

theorem sum_top {M : Type*} [AddCommMonoid M] (h : 0 < r) (f : J → M)
    (off : ∀ i, step (Fin.last r) i = 0 → f i = 0) :
    ∑ i, f i = f 0 + f (second h) := by
  have z : (0 : J) ≠ second h := by simp [second,Fin.ext_iff]
  rw [← Finset.sum_pair z]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ n
  apply off
  by_contra b
  exact n (by simpa only [Finset.mem_insert,Finset.mem_singleton] using (top_channels h i).mp b)

theorem sum (h : 0 < r) :
    twistScalar k R A.top ^ 2 * ribbonSimpleDimensionOver k R A.top =
      ribbonSimpleDimensionOver k R (A.label 0) * A.eigen R 0 +
      ribbonSimpleDimensionOver k R (A.label (second h)) * A.eigen R (second h) := by
  let := Fintype.ofEquiv _ A.label
  rw [twist_sq_dimension,← Equiv.sum_comp A.label]
  let f (i : J) := ribbonSimpleDimensionOver k R (A.label i) * A.eigen R i
  apply sum_top h f
  intro i b
  unfold f
  rw [A.absent R i b,mul_zero]


theorem twist_nonzero (i : SimpleClass C) : twistScalar k R i ≠ 0 := by
  intro z
  have t := twistScalar_smul_id k R i
  rw [z,zero_smul] at t
  exact id_nonzero i.rep (by erw [← R.θ.hom_inv_id_app i.rep,← t,zero_comp])

omit [IsAlgClosed k] in
private theorem signs [CharZero k] {a b c d : k} (ha : a^2 = c^2) (hb : b^2 = d^2)
    (p : a+b = c+d) (n : a+b ≠ 0) : a = c ∧ b = d := by
  have w : (a+b) * (a-c) = 0 := by
    linear_combination (ha - hb + (a+b-c+d) * p) / 2
  have h := (mul_eq_zero.mp w).resolve_left n
  rw [sub_eq_zero] at h
  exact ⟨h,add_left_cancel (h ▸ p : c+b = c+d)⟩

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory k D]
    (B : Alcove k r D) (S : RibbonStructure D)

theorem eigen_eq [CharZero k] (h : 0 < r)
    (d : ∀ i, ribbonSimpleDimensionOver k R (A.label i) = ribbonSimpleDimensionOver k S (B.label i))
    (t : ∀ i, twistScalar k R (A.label i) = twistScalar k S (B.label i)) (i : J) :
    A.eigen R i = B.eigen S i := by
  let m (j : J) := ribbonSimpleDimensionOver k S (B.label j)
  have a := A.sum R h
  unfold top at a
  simp only [t,d] at a
  have p := a.symm.trans (B.sum S h)
  have n : m 0 * A.eigen R 0 + m (second h) * A.eigen R (second h) ≠ 0 := by
    rw [← a]
    exact mul_ne_zero (pow_ne_zero _ (twist_nonzero _ _)) (ribbonSimpleDimensionOver_ne_zero _ _ _)
  have q (j : J) (z : step (Fin.last r) j ≠ 0) :
      (m j * A.eigen R j)^2 = (m j * B.eigen S j)^2 := by
    rw [mul_pow,mul_pow,A.square R j z,B.square S j z,t]
  have b := signs (q 0 (by simp [step])) (q (second h) (by simp [step,second])) p n
  by_cases z : step (Fin.last r) i = 0
  · rw [A.absent R _ z,B.absent S _ z]
  have w := (top_channels h i).mp z
  apply mul_left_cancel₀ (ribbonSimpleDimensionOver_ne_zero k S (B.label i))
  rcases w with rfl | rfl
  · exact b.1
  · exact b.2

end Alcove

end CatLib.SlTwo.Tadpole
