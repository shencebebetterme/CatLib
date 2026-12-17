/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:33:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenter
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.FusionCategory.Center.FPDimension
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # Positive and reverse central lifts in a nondegenerate braided fusion category

The two sections intersect on the tensor unit alone. Rigidity then computes
the Hom spaces between their tensor products. The FP dimension of the
Drinfeld center shows that pairs of simples exhaust its simple objects.
See EGNO, Proposition 8.20.12.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]

/-- The center section associated to the reversed braiding. -/
abbrev reverseBraided : A ⥤ Center A := @Center.ofBraided A _ _ (reverseBraiding A)

/-- An object appearing in both braided sections centralizes the entire category. -/
theorem transparent_of_braidedLift_iso {X Y : A}
    (e : Center.ofBraidedObj X ≅ (reverseBraided (A:=A)).obj Y) (Z : A) :
    (doubleBraiding X Z).hom = 𝟙 _ :=
  RelativeCenter.centralizes_of_sectionIso (𝟭 A) ((RelativeCenter.restrict (𝟭 A)).mapIso e) Z

variable (K : Type*) [Field K] [IsAlgClosed K] [RigidCategory A] [Abelian A] [Linear K A]
  [MonoidalPreadditive A] [IsFusionCategory K A] [Fintype (SimpleClass A)]

namespace Nondegenerate

omit [Fintype (SimpleClass A)] [IsAlgClosed K] in
/-- An isomorphism between the two central sections singles out a transparent simple. -/
theorem braidedLift_intersection (nd : IsMugerNondegenerate A) (i j : SimpleClass A)
    (e : Center.ofBraidedObj i.rep ≅ (reverseBraided (A:=A)).obj j.rep) :
    i = fusionUnitClass K ∧ j = fusionUnitClass K := by
  let := FusionCategory.ofExisting K A
  let := BraidedFusionCategory.ofExisting K A
  have ii := (isMugerNondegenerate_iff K).mp nd i (fun j => transparent_of_braidedLift_iso e j.rep)
  let f : i.rep ≅ j.rep := (Center.forget A).mapIso e
  have eq : i = j := i.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨f⟩).trans j.of_rep)
  exact ⟨ii, eq ▸ ii⟩

variable [IsFusionCategory K (Center A)]

private instance sectionAdditive : (Center.ofBraided A).Additive where
  map_add := by intros; ext; rfl

omit [Linear K A] [IsFusionCategory K A] [Fintype (SimpleClass A)] [IsFusionCategory K (Center A)] in
private theorem sectionSimple (X : A) [Simple X] : Simple ((Center.ofBraided A).obj X) := by
  let : Simple ((Center.forget A).obj ((Center.ofBraided A).obj X)) := inferInstanceAs (Simple X)
  exact (Center.forget A).simple_of_simple_obj _

/-- The dimension of a Hom space across the two braided embeddings counts
only the unit components. -/
theorem braidedSections_hom_finrank (nd : IsMugerNondegenerate A) (X Y : A) :
    Module.finrank K ((Center.ofBraided A).obj X ⟶ reverseBraided.obj Y) =
      Module.finrank K ((fusionUnitClass K).rep ⟶ X) * Module.finrank K ((fusionUnitClass K).rep ⟶ Y) := by
  let F := Center.ofBraided A
  let G := reverseBraided (A:=A)
  let : G.Additive := by
    let := reverseBraiding A
    exact sectionAdditive
  let u := fusionUnitClass (C:=A) K
  let posSimple (i : SimpleClass A) : Simple (F.obj i.rep) := sectionSimple _
  let negSimple (i : SimpleClass A) : Simple (G.obj i.rep) := by
    let := reverseBraiding A
    exact sectionSimple i.rep
  have unitIso : F.obj u.rep ≅ G.obj u.rep :=
    F.mapIso (fusionUnitClassRepIso K) ≪≫ (Functor.Monoidal.εIso F).symm ≪≫
      Functor.Monoidal.εIso G ≪≫ (G.mapIso (fusionUnitClassRepIso K)).symm
  have cross (i j : SimpleClass A) : Module.finrank K (F.obj i.rep ⟶ G.obj j.rep) =
      if i=u ∧ j=u then 1 else 0 := by
    rw [finrank_hom_simple_simple]
    congr 1
    apply propext
    constructor
    · rintro ⟨f⟩
      exact braidedLift_intersection (K := K) nd i j f
    · rintro ⟨rfl,rfl⟩
      exact ⟨unitIso⟩
  have one (j : SimpleClass A) : Module.finrank K (F.obj X ⟶ G.obj j.rep) =
      if j=u then Module.finrank K (u.rep ⟶ X) else 0 := by
    rw [←simple_hom_finrank_swap K (G.obj j.rep),hom_finrank_image K F]
    simp_rw [simple_hom_finrank_swap K (G.obj j.rep),cross]
    by_cases e : j=u <;> simp [e]
  change Module.finrank K (F.obj X ⟶ G.obj Y)=_
  rw [hom_finrank_image K G]
  simp_rw [one]
  simp [u,Nat.mul_comm]

@[instance_reducible] private def sectionPairing (X Y : A) [ExactPairing X Y] :
    ExactPairing ((Center.ofBraided A).obj X) ((Center.ofBraided A).obj Y) := by
  let : ExactPairing ((Center.forget A).obj ((Center.ofBraided A).obj X))
      ((Center.forget A).obj ((Center.ofBraided A).obj Y)) := inferInstanceAs (ExactPairing X Y)
  apply ExactPairing.ofFaithful (Center.forget A)
    (Functor.LaxMonoidal.μ (Center.ofBraided A) Y X ≫ (Center.ofBraided A).map (ε_ X Y) ≫ Functor.OplaxMonoidal.η (Center.ofBraided A))
    (Functor.LaxMonoidal.ε (Center.ofBraided A) ≫ (Center.ofBraided A).map (η_ X Y) ≫ Functor.OplaxMonoidal.δ (Center.ofBraided A) X Y)
  · change (𝟙 _ ≫ ε_ X Y ≫ 𝟙 _) = 𝟙 _ ≫ ε_ X Y ≫ 𝟙 _
    rfl
  · change (𝟙 _ ≫ η_ X Y ≫ 𝟙 _) = 𝟙 _ ≫ η_ X Y ≫ 𝟙 _
    rfl

/-- Adjunction moves the positive factors to the source and the reverse factors
to the target. The resulting Hom dimension factors for arbitrary objects. -/
theorem braidedPairObjects_hom_finrank (nd : IsMugerNondegenerate A)
    (i j k l : A) :
    Module.finrank K ((Center.ofBraided A).obj i ⊗ reverseBraided.obj j ⟶
      (Center.ofBraided A).obj k ⊗ reverseBraided.obj l) =
      Module.finrank K (k ⟶ i) * Module.finrank K (j ⟶ l) := by
  let F := Center.ofBraided A
  let G := reverseBraided (A:=A)
  let := sectionPairing k (kᘁ : A)
  let : ExactPairing (G.obj j) (G.obj (jᘁ : A)) := by
    let := reverseBraiding A
    exact sectionPairing _ _
  have move := (tensorRightHomLinearEquiv K (F.obj i) (G.obj j)
    (G.obj (jᘁ : A)) (F.obj k ⊗ G.obj l)).trans
    ((Linear.homCongr K (Iso.refl _) (α_ (F.obj k) (G.obj l) (G.obj (jᘁ : A)))).trans
    ((tensorLeftHomLinearEquiv K (F.obj i) (F.obj k) (F.obj (kᘁ : A))
      (G.obj l ⊗ G.obj (jᘁ : A))).symm.trans (Linear.homCongr K
      (Functor.Monoidal.μIso F (kᘁ : A) i) (Functor.Monoidal.μIso G l (jᘁ : A)))))
  have coeff (a b : A) : Module.finrank K ((fusionUnitClass K).rep ⟶ b ⊗ aᘁ) =
      Module.finrank K (a ⟶ b) := by
    let e := Linear.homCongr K (fusionUnitClassRepIso (C:=A) K) (Iso.refl (b ⊗ aᘁ))
    rw [e.finrank_eq,←(tensorRightHomLinearEquiv K (𝟙_ A) a (aᘁ : A) b).finrank_eq,
      (Linear.homCongr K (λ_ a) (Iso.refl b)).finrank_eq]
  rw [move.finrank_eq,braidedSections_hom_finrank (K := K) nd,
    (Linear.homCongr K (Iso.refl _) (β_ (kᘁ : A) i)).finrank_eq,coeff,coeff]

/-- Hom spaces between paired lifts of simples have the Kronecker pairing
on the full set of pairs. -/
theorem braidedPair_hom_finrank (nd : IsMugerNondegenerate A)
    (i j k l : SimpleClass A) :
    Module.finrank K ((Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep ⟶
      (Center.ofBraided A).obj k.rep ⊗ reverseBraided.obj l.rep) =
      (if k=i then 1 else 0) * (if j=l then 1 else 0) := by
  rw [braidedPairObjects_hom_finrank (K := K) nd,simpleClass_hom_finrank,simpleClass_hom_finrank]

include K in
/-- The two braided lifts of any pair of simples have simple tensor product. -/
theorem braidedPair_simple (nd : IsMugerNondegenerate A) (i j : SimpleClass A) :
    Simple ((Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep) := by
  let X := (Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep
  have e : Module.finrank K (X ⟶ X) = 1 := by simpa using braidedPair_hom_finrank (K := K) nd i j i j
  have dim : Module.finrank K (End X) = 1 := End.linearEquiv.finrank_eq.trans e
  let : FiniteDimensional K (End X) := End.linearEquiv.symm.finiteDimensional
  let : Nontrivial (End X) := (Module.finrank_pos_iff (R:=K)).mp (by omega)
  apply (IsMultifusionCategory.semisimple (k:=K) X).simple_of_scalar_end K
  exact ⟨(algebraMap K _).injective,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Algebra.linearMap K (End X)) (by rw [Module.finrank_self,dim])).mp (algebraMap K _).injective⟩

include K in
/-- The simple central label of a pair of braided simple lifts. -/
def braidedPairLabel (nd : IsMugerNondegenerate A) :
    SimpleClass A × SimpleClass A → SimpleClass (Center A) := fun ij =>
  @SimpleClass.of _ _ _ _ (braidedPair_simple (K := K) nd ij.1 ij.2)

include K in
theorem braidedPairLabel_injective (nd : IsMugerNondegenerate A) :
    Function.Injective (braidedPairLabel (K := K) nd) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  let Aij := (Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep
  let Akl := (Center.ofBraided A).obj k.rep ⊗ reverseBraided.obj l.rep
  let : Simple Aij := braidedPair_simple (K := K) nd i j
  let : Simple Akl := braidedPair_simple (K := K) nd k l
  have z : Module.finrank K (Aij ⟶ Akl)=1 := by
    have iso : Nonempty (Aij ≅ Akl) := SimpleClass.of_eq_iff.mp h
    simp [finrank_hom_simple_simple,iso]
  have eq := (braidedPair_hom_finrank (K := K) nd i j k l).symm.trans z
  split_ifs at eq with a b
  all_goals simp_all

include K in
def braidedPairLabelRepIso (nd : IsMugerNondegenerate A)
    (i j : SimpleClass A) : (braidedPairLabel (K := K) nd (i,j)).rep ≅
      (Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep :=
  @SimpleClass.repOfIso _ _ _ _ (braidedPair_simple (K := K) nd i j)

/-- Fusion of paired central labels is componentwise. -/
theorem braidedPairLabel_fusion (nd : IsMugerNondegenerate A)
    (i j k : SimpleClass A × SimpleClass A) :
    fusionMultiplicity K (braidedPairLabel (K := K) nd i).rep (braidedPairLabel (K := K) nd j).rep
      (braidedPairLabel (K := K) nd k).rep =
      fusionMultiplicity K i.1.rep j.1.rep k.1.rep * fusionMultiplicity K i.2.rep j.2.rep k.2.rep := by
  let F := Center.ofBraided A
  let G := reverseBraided (A:=A)
  let e (s : SimpleClass A × SimpleClass A) := braidedPairLabelRepIso (K := K) nd s.1 s.2
  rw [fusionMultiplicity_congr K (e i) (e j) (e k)]
  let w₁ : (F.obj i.1.rep ⊗ G.obj i.2.rep) ⊗ (F.obj j.1.rep ⊗ G.obj j.2.rep) ≅
      (F.obj i.1.rep ⊗ F.obj j.1.rep) ⊗ (G.obj i.2.rep ⊗ G.obj j.2.rep) :=
    ⟨tensorμ _ _ _ _,tensorδ _ _ _ _,tensorμ_tensorδ ..,tensorδ_tensorμ ..⟩
  let w := w₁ ≪≫ ((Functor.Monoidal.μIso F _ _) ⊗ᵢ (Functor.Monoidal.μIso G _ _))
  unfold fusionMultiplicity
  rw [(Linear.homCongr K (Iso.refl _) w).finrank_eq,braidedPairObjects_hom_finrank (K := K) nd,
    ←simple_hom_finrank_swap K k.1.rep]

variable [Fintype (SimpleClass (Center A))]

include K in
/-- The paired sections enumerate all central simples. Exhaustivity follows from
the global FP dimension identity and positivity of each missing simple's dimension. -/
def braidedPairEquiv (nd : IsMugerNondegenerate A) :
    SimpleClass A × SimpleClass A ≃ SimpleClass (Center A) := by
  let := FusionCategory.ofExisting K A
  let := FusionCategory.ofExisting K (Center A)
  let f := braidedPairLabel (K := K) nd
  have inj := braidedPairLabel_injective (K := K) nd
  let d (i : SimpleClass A) := fusionFPDim K i.rep
  let w (b : SimpleClass (Center A)) := fusionFPDim K b.rep ^ 2
  have dim (i j : SimpleClass A) : w (f (i,j)) = d i ^ 2 * d j ^ 2 := by
    let F := Center.forget A
    have mapdim (X : Center A) := fusionFPDim_map K F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm X
    let e := F.mapIso (braidedPairLabelRepIso (K := K) nd i j)
    change fusionFPDim K (f (i,j)).rep ^ 2 = _
    rw [← mapdim, fusionFPDim_iso K e]
    change fusionFPDim K (i.rep ⊗ j.rep) ^ 2 = _
    rw [fusionFPDim_tensor, mul_pow]
  have all : ∑ ij, w (f ij) = ∑ b, w b := by
    have hz : (∑ b, w b) = fusionGlobalFPDim (C := Center A) K :=
      (fusionGlobalFPDim_numbering K (Equiv.refl (SimpleClass (Center A)))).symm
    rw [hz]
    rw [globalFPDim_center_of_fusion, fusionGlobalFPDim_numbering K (Equiv.refl (SimpleClass A))]
    change _ = (∑ i, d i ^ 2) ^ 2
    rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]
    simp only [dim, Finset.mul_sum]
  refine Equiv.ofBijective f ⟨inj,?_⟩
  intro b
  by_contra miss
  have outside : b ∉ Finset.univ.image f := by simpa using miss
  have lt := Finset.sum_lt_sum_of_subset (f := w) (Finset.subset_univ (Finset.univ.image f))
    (Finset.mem_univ b) outside (sq_pos_of_pos (fusionFPDim_rep_pos K b)) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image (fun _ _ _ _ h => inj h), all] at lt
  exact lt_irrefl _ lt

@[simp] theorem braidedPairEquiv_apply (nd : IsMugerNondegenerate A) (ij : SimpleClass A × SimpleClass A) :
    braidedPairEquiv K nd ij = braidedPairLabel (K := K) nd ij := rfl

end Nondegenerate
end CatLib.FusionCenter
