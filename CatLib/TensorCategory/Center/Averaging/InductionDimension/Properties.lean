/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Center.InductionDimension.
-/
module
/-
Multiplicities and dimensions for the induction to the Drinfeld centre.
-/
public import CatLib.TensorCategory.Center.Averaging.Induction.Properties
public import CatLib.TensorCategory.Center.Averaging.InductionDimension
public import CatLib.CategoryTheory.Semisimple.SplitProj.Properties
public import CatLib.TensorCategory.PivotalDim.Properties
public import CatLib.TensorCategory.Center.Fusion.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Multiplicities and dimensions for the induction to the Drinfeld centre -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

attribute [local instance] CatLib.TensorCategory.centerPreadditive CatLib.TensorCategory.centerLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [MonoidalPreadditive C]

section Forget

/-- The forgetful image of a decomposition in the centre: a decomposition of the underlying
object over the underlying objects of the family. -/
def decompositionForget {A : Type*} {Y : A → Center C} {Z : Center C} (E : Decomposition Y Z) :
    Decomposition (fun a => (Y a).1) Z.1 where
  n := E.n
  idx := E.idx
  ι s := (E.ι s).f
  π s := (E.π s).f
  ι_π s := congrArg Center.Hom.f (E.ι_π s)
  ι_π_ne s s' hs :=
    (congrArg Center.Hom.f (E.ι_π_ne s s' hs)).trans (CatLib.TensorCategory.center_zero_f _ _)
  total :=
    (CatLib.TensorCategory.center_sum_f Finset.univ fun s => E.π s ≫ E.ι s).symm.trans
      (congrArg Center.Hom.f E.total)

end Forget

section Count

variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable [∀ i, HasBiproduct (summand X X' (X i))] (h : IsSplitSemisimple k X) [RigidCategory C]
variable {A : Type*} [Fintype A] (Y : A → Center C) (τ : ∀ B : C, (B ⟶ B) → k)

/-- **Twisted dimension count.** In the setting of `sum_sq_cyclic_id_center`, let `τ` moreover
be linear, and let `th i` be an endomorphism of the induction of `X i` which acts on every
summand of type `Y a` of every decomposition by the scalar `t a`. Then
`∑ₐ t a · d(Yₐ)² = ∑ᵢ d(Xᵢ) · τ (th i)`. -/
theorem sum_mul_sq_cyclic_id_center (h0 : ∀ i, 𝟙 (X i) ≠ 0) (oY : HomOrthogonal Y)
    (hsY : ∀ a (f : Y a ⟶ Y a), ∃ c : k, f = c • 𝟙 (Y a)) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0)
    (hdY : ∀ i, Nonempty (Decomposition Y (induction X' (X i) h)))
    (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (hsmul : ∀ (B : C) (c : k) (f : B ⟶ B), τ B (c • f) = c * τ B f)
    (t : A → k) (th : ∀ i, indObj X X' (X i) ⟶ indObj X X' (X i))
    (hth : ∀ i (E : Decomposition Y (induction X' (X i) h)) (s : Fin E.n),
      (E.ι s).f ≫ th i ≫ (E.π s).f = t (E.idx s) • 𝟙 (Y (E.idx s)).1) :
    ∑ a, t a * τ (Y a).1 (𝟙 _) ^ 2 =
      ∑ i, τ (X i) (𝟙 _) * τ (indObj X X' (X i)) (th i) := by
  have step1 : ∀ a, τ (Y a).1 (𝟙 _) =
      ∑ i, Module.finrank k (X i ⟶ (Y a).1) • τ (X i) (𝟙 _) := fun a =>
    (h.decomp (Y a).1).some.cyclic_id_eq_sum_finrank_smul h.orth h.scalar h0 τ hzero hadd hcyc
  have step3 : ∀ i, τ (indObj X X' (X i)) (th i) =
      ∑ a, Module.finrank k (X i ⟶ (Y a).1) • (t a * τ (Y a).1 (𝟙 _)) := by
    intro i
    obtain ⟨E⟩ := hdY i
    have e1 : τ (indObj X X' (X i)) (th i) =
        ∑ s, τ (Y (E.idx s)).1 ((E.ι s).f ≫ th i ≫ (E.π s).f) :=
      (decompositionForget E).cyclic_eq_sum τ hzero hadd hcyc (th i)
    have e2 : ∑ s, t (E.idx s) * τ (Y (E.idx s)).1 (𝟙 _) =
        ∑ a, Module.finrank k (Y a ⟶ induction X' (X i) h) • (t a * τ (Y a).1 (𝟙 _)) :=
      E.sum_idx oY hsY hY0 fun a => t a * τ (Y a).1 (𝟙 _)
    rw [e1, Finset.sum_congr rfl fun s _ => by rw [hth i E s, hsmul], e2]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← E.finrank_hom_comm oY hsY hY0 a, finrank_induction_hom X' h (Y a)]
  calc ∑ a, t a * τ (Y a).1 (𝟙 _) ^ 2
      = ∑ a, ∑ i, τ (X i) (𝟙 _) *
          (Module.finrank k (X i ⟶ (Y a).1) • (t a * τ (Y a).1 (𝟙 _))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sq]
        nth_rewrite 1 [step1 a]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [nsmul_eq_mul]
        ring
    _ = ∑ i, τ (X i) (𝟙 _) *
          ∑ a, Module.finrank k (X i ⟶ (Y a).1) • (t a * τ (Y a).1 (𝟙 _)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [← step3 i]

end Count

section ScalarDim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable [RigidCategory C] [PivotalStructure C] [TraceSpherical C] [HasFiniteBiproducts C]

omit [TraceSpherical C] in
/-- **Twisted dimension count in a pivotal category.** Let `th i` be an endomorphism of the
induction of `X i` which acts on every summand of type `Y a` of every decomposition by the
scalar `t a`. Then `∑ₐ t a · d(Yₐ)² = ∑ᵢ d(Xᵢ) · tr (th i)`, with scalar dimensions and scalar
traces. -/
theorem sum_mul_sq_scalarDim_center (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {ι : Type w} [Fintype ι] {X : ι → C} (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    {A : Type*} [Fintype A] (Y : A → Center C) (hY : IsSplitSemisimple k Y)
    (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (t : A → k)
    (th : ∀ i, indObj X (fun i => ((X i)ᘁ : C)) (X i) ⟶ indObj X (fun i => ((X i)ᘁ : C)) (X i))
    (hth : ∀ i (E : Decomposition Y (induction (fun i => ((X i)ᘁ : C)) (X i) h)) (s : Fin E.n),
      (E.ι s).f ≫ th i ≫ (E.π s).f = t (E.idx s) • 𝟙 (Y (E.idx s)).1) :
    ∑ a, t a * ChosenPivotal.scalarRightDim k (Y a).1 ^ 2 =
      ∑ i, ChosenPivotal.scalarRightDim k (X i) * ChosenPivotal.scalarRightTrace k (th i) :=
  sum_mul_sq_cyclic_id_center (fun i => ((X i)ᘁ : C)) h Y
    (fun _ f => ChosenPivotal.scalarRightTrace k f) h0 hY.orth hY.scalar hY0
    (fun _ => hY.decomp _) (ChosenPivotal.scalarRightTrace_zero k)
    (fun _ f g => ChosenPivotal.scalarRightTrace_add k hunit f g)
    (fun _ _ f g => ChosenPivotal.scalarRightTrace_comp_comm k f g)
    (fun _ c f => ChosenPivotal.scalarRightTrace_smul k hunit c f) t th hth

end ScalarDim

section PivotalMates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
variable [RightRigidCategory C] [PivotalStructure C]
variable {ι : Type w} (X : ι → C) (V : C)

attribute [local instance] ChosenPivotal.leftDualPairing

omit [Preadditive C] in
/-- In a pivotal category, the two-sided dual `(Xⱼᘁ ⊗ Vᘁ) ⊗ Xⱼ` of the summand
`Xⱼᘁ ⊗ V ⊗ Xⱼ`, with the tensor products of the pivotal pairings, is compatible with the
pivotal structure. -/
theorem matesAgree_id_summand (j : ι) :
    MatesAgree ((X j)ᘁ ⊗ V ⊗ X j) (((X j)ᘁ ⊗ (Vᘁ : C)) ⊗ X j) ((X j)ᘁ ⊗ V ⊗ X j)
      (((X j)ᘁ ⊗ V ⊗ X j)ᘁ : C) (𝟙 _) :=
  ChosenPivotal.matesAgree_id_tensor (ChosenPivotal.matesAgree_id_rightDual (X j))
    (ChosenPivotal.matesAgree_id_tensor (matesAgree_id V (Vᘁ : C))
      (matesAgree_id (X j) ((X j)ᘁ : C)))

variable [HasBiproduct (summand X (fun i => ((X i)ᘁ : C)) V)]

/-- In a pivotal category, the two mates of the inclusion of a summand into
`⨁ᵢ Xᵢᘁ ⊗ V ⊗ Xᵢ` agree, the dual of the summand `Xⱼᘁ ⊗ V ⊗ Xⱼ` being `(Xⱼᘁ ⊗ Vᘁ) ⊗ Xⱼ` with
the tensor products of the pivotal pairings. -/
theorem matesAgree_inj (j : ι) :
    MatesAgree ((X j)ᘁ ⊗ V ⊗ X j) (((X j)ᘁ ⊗ (Vᘁ : C)) ⊗ X j)
      (indObj X (fun i => ((X i)ᘁ : C)) V) ((indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
      (inj X (fun i => ((X i)ᘁ : C)) V j) :=
  ChosenPivotal.matesAgree_of_matesAgree_id (matesAgree_id_summand X V j)
    (matesAgree_id _ _) _

/-- In a pivotal category, the two mates of the projection of `⨁ᵢ Xᵢᘁ ⊗ V ⊗ Xᵢ` to a summand
agree, the dual of the summand `Xⱼᘁ ⊗ V ⊗ Xⱼ` being `(Xⱼᘁ ⊗ Vᘁ) ⊗ Xⱼ` with the tensor products
of the pivotal pairings. -/
theorem matesAgree_prj (j : ι) :
    MatesAgree (indObj X (fun i => ((X i)ᘁ : C)) V) ((indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
      ((X j)ᘁ ⊗ V ⊗ X j) (((X j)ᘁ ⊗ (Vᘁ : C)) ⊗ X j)
      (prj X (fun i => ((X i)ᘁ : C)) V j) :=
  ChosenPivotal.matesAgree_of_matesAgree_id (matesAgree_id _ _)
    (matesAgree_id_summand X V j) _

end PivotalMates

end CenterInduction
