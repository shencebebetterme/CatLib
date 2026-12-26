/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Multiplicities and dimensions for the induction to the Drinfeld centre.
-/
public import CatLib.TensorCategory.Center.Averaging.Induction
public import CatLib.CategoryTheory.Semisimple.SplitProj
public import CatLib.TensorCategory.PivotalDim
public import CatLib.TensorCategory.Center.Fusion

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

section Linear

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (h : IsSplitSemisimple k X) [RigidCategory C]

/-- The adjunction between induction and the forgetful functor, as a linear equivalence. -/
noncomputable def inductionHomLinearEquiv {V : C} [HasBiproduct (summand X X' V)]
    (Y : Center C) : (induction X' V h ⟶ Y) ≃ₗ[k] (V ⟶ Y.1) where
  toFun Ψ := inductionUnit X' V h ≫ Ψ.f
  invFun Φ := inductionDesc X' h Y Φ
  map_add' Ψ Ψ' :=
    (congrArg (inductionUnit X' V h ≫ ·) (CatLib.TensorCategory.center_add_f Ψ Ψ')).trans
      (Preadditive.comp_add _ _ _ _ _ _)
  map_smul' r Ψ :=
    (congrArg (inductionUnit X' V h ≫ ·) (CatLib.TensorCategory.center_smul_f k r Ψ)).trans
      (Linear.comp_smul _ _ _ _ _ _)
  left_inv := (inductionHomEquiv X' h Y).left_inv
  right_inv := (inductionHomEquiv X' h Y).right_inv

/-- Morphisms in the centre out of the induction of `V` and morphisms out of `V` form spaces of
the same dimension. -/
theorem finrank_induction_hom {V : C} [HasBiproduct (summand X X' V)] (Y : Center C) :
    Module.finrank k (induction X' V h ⟶ Y) = Module.finrank k (V ⟶ Y.1) :=
  (inductionHomLinearEquiv X' h Y).finrank_eq

/-- Every object of the centre whose underlying object is not zero receives a morphism with
nonzero underlying morphism from the induction of a member of the family. -/
theorem exists_induction_hom_ne_zero [∀ i, HasBiproduct (summand X X' (X i))] (Y : Center C)
    (hY : 𝟙 Y.1 ≠ 0) : ∃ (i : ι) (Ψ : induction X' (X i) h ⟶ Y), Ψ.f ≠ 0 := by
  obtain ⟨T, b⟩ := Y
  change 𝟙 T ≠ 0 at hY
  obtain ⟨D⟩ := h.decomp T
  by_contra hcon
  apply hY
  rw [← D.total]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : inductionUnit X' (X (D.idx j)) h ≫ (inductionDesc X' h ⟨T, b⟩ (D.ι j)).f = D.ι j :=
    (inductionHomEquiv X' h ⟨T, b⟩).right_inv (D.ι j)
  have e0 : (inductionDesc X' h ⟨T, b⟩ (D.ι j)).f = 0 :=
    not_not.mp fun hne => hcon ⟨D.idx j, inductionDesc X' h ⟨T, b⟩ (D.ι j), hne⟩
  have e1 : D.ι j = 0 := e.symm.trans ((congrArg _ e0).trans comp_zero)
  rw [e1, comp_zero]

end Linear

section Trace

variable {ι : Type w} [Fintype ι] (X X' : ι → C) (V : C) [HasBiproduct (summand X X' V)]
variable {M : Type*} [AddCommMonoid M] (τ : ∀ B : C, (B ⟶ B) → M)

omit [MonoidalPreadditive C] in
/-- A cyclic additive function on endomorphisms takes an endomorphism of `⨁ᵢ X' i ⊗ V ⊗ X i` to
the sum of its values on the diagonal blocks. -/
theorem cyclic_indObj (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (f : indObj X X' V ⟶ indObj X X' V) :
    τ (indObj X X' V) f = ∑ i, τ (X' i ⊗ V ⊗ X i) (inj X X' V i ≫ f ≫ prj X X' V i) := by
  have hsum : ∀ (s : Finset ι) (g : ι → (indObj X X' V ⟶ indObj X X' V)),
      τ (indObj X X' V) (∑ j ∈ s, g j) = ∑ j ∈ s, τ (indObj X X' V) (g j) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have e : f = ∑ i, (f ≫ prj X X' V i) ≫ inj X X' V i := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, prj_inj_total, Category.comp_id]
  calc τ (indObj X X' V) f = τ (indObj X X' V) (∑ i, (f ≫ prj X X' V i) ≫ inj X X' V i) := by
        rw [← e]
    _ = ∑ i, τ (indObj X X' V) ((f ≫ prj X X' V i) ≫ inj X X' V i) := hsum _ _
    _ = _ := Finset.sum_congr rfl fun i _ => hcyc _ _ _ _

omit [MonoidalPreadditive C] in
/-- A cyclic additive function on endomorphisms takes the identity of `⨁ᵢ X' i ⊗ V ⊗ X i` to the
sum of its values on the identities of the summands. -/
theorem cyclic_id_indObj (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f)) :
    τ (indObj X X' V) (𝟙 _) = ∑ i, τ (X' i ⊗ V ⊗ X i) (𝟙 _) := by
  rw [cyclic_indObj X X' V τ hzero hadd hcyc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.id_comp, biproduct.ι_π_self]

omit [MonoidalPreadditive C] in
/-- **Dimension of the induced object.** For a cyclic additive function `τ` with values in a
commutative semiring which is multiplicative on identities of tensor products, the dimension
of `⨁ᵢ X' i ⊗ V ⊗ X i` is the dimension of `V` times `∑ᵢ d(X' i) d(X i)`. -/
theorem cyclic_id_indObj_mul {R : Type*} [CommSemiring R] (τ : ∀ B : C, (B ⟶ B) → R)
    (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (hmul : ∀ B B' : C, τ (B ⊗ B') (𝟙 _) = τ B (𝟙 B) * τ B' (𝟙 B')) :
    τ (indObj X X' V) (𝟙 _) = τ V (𝟙 V) * ∑ i, τ (X' i) (𝟙 _) * τ (X i) (𝟙 _) := by
  rw [cyclic_id_indObj X X' V τ hzero hadd hcyc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmul, hmul]
  ring

end Trace

section Count

variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable [∀ i, HasBiproduct (summand X X' (X i))] (h : IsSplitSemisimple k X) [RigidCategory C]
variable {A : Type*} [Fintype A] (Y : A → Center C) (τ : ∀ B : C, (B ⟶ B) → k)

/-- The dimension of the induction of a member of the family, as a sum over a finite split
family `Y` of objects of the centre over which it decomposes: the multiplicity of `Y a` is
`dim (X i ⟶ (Y a).1)`. -/
theorem cyclic_id_induction_eq_sum (oY : HomOrthogonal Y)
    (hsY : ∀ a (f : Y a ⟶ Y a), ∃ c : k, f = c • 𝟙 (Y a)) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0)
    (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (i : ι) (E : Decomposition Y (induction X' (X i) h)) :
    τ (indObj X X' (X i)) (𝟙 _) =
      ∑ a, Module.finrank k (X i ⟶ (Y a).1) • τ (Y a).1 (𝟙 _) := by
  have key := E.cyclic_id_eq_sum_finrank_to_smul oY hsY hY0
    (fun (B : Center C) (f : B ⟶ B) => τ B.1 f.f)
    (fun B => (congrArg (τ B.1) (CatLib.TensorCategory.center_zero_f B B)).trans (hzero B.1))
    (fun B f g => (congrArg (τ B.1) (CatLib.TensorCategory.center_add_f f g)).trans (hadd B.1 f.f g.f))
    (fun B B' f g => hcyc B.1 B'.1 f.f g.f)
  rw [show τ (indObj X X' (X i)) (𝟙 _) = τ (induction X' (X i) h).1 (Center.Hom.f (𝟙 (induction X' (X i) h)))
    from rfl, key]
  exact Finset.sum_congr rfl fun a _ => by
    rw [finrank_induction_hom X' h (Y a)]
    rfl

/-- **Dimension of the centre.** Let `X` be a finite split semisimple family of a rigid linear
monoidal category, and let `Y` be a finite Hom-orthogonal family of nonzero objects of the
centre with scalar endomorphisms over which the induction of every `X i` decomposes. Let `τ` be
a cyclic additive function on endomorphisms which is multiplicative on identities of tensor
products and takes the same value on the identities of `X i` and of its dual. Then the sum of
the squares of the dimensions of the `Y a` is the square of the sum of the squares of the
dimensions of the `X i`. -/
theorem sum_sq_cyclic_id_center (h0 : ∀ i, 𝟙 (X i) ≠ 0) (oY : HomOrthogonal Y)
    (hsY : ∀ a (f : Y a ⟶ Y a), ∃ c : k, f = c • 𝟙 (Y a)) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0)
    (hdY : ∀ i, Nonempty (Decomposition Y (induction X' (X i) h)))
    (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (hmul : ∀ B B' : C, τ (B ⊗ B') (𝟙 _) = τ B (𝟙 B) * τ B' (𝟙 B'))
    (hdual : ∀ i, τ (X' i) (𝟙 _) = τ (X i) (𝟙 _)) :
    ∑ a, τ (Y a).1 (𝟙 _) ^ 2 = (∑ i, τ (X i) (𝟙 _) ^ 2) ^ 2 := by
  have step1 : ∀ a, τ (Y a).1 (𝟙 _) =
      ∑ i, Module.finrank k (X i ⟶ (Y a).1) • τ (X i) (𝟙 _) := fun a =>
    (h.decomp (Y a).1).some.cyclic_id_eq_sum_finrank_smul h.orth h.scalar h0 τ hzero hadd hcyc
  have step2 : ∀ i, τ (indObj X X' (X i)) (𝟙 _) =
      τ (X i) (𝟙 _) * ∑ j, τ (X j) (𝟙 _) ^ 2 := by
    intro i
    rw [cyclic_id_indObj_mul X X' (X i) τ hzero hadd hcyc hmul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hdual, sq]
  have step3 : ∀ i, τ (indObj X X' (X i)) (𝟙 _) =
      ∑ a, Module.finrank k (X i ⟶ (Y a).1) • τ (Y a).1 (𝟙 _) := fun i =>
    cyclic_id_induction_eq_sum X' h Y τ oY hsY hY0 hzero hadd hcyc i (hdY i).some
  calc ∑ a, τ (Y a).1 (𝟙 _) ^ 2
      = ∑ a, ∑ i, τ (X i) (𝟙 _) *
          (Module.finrank k (X i ⟶ (Y a).1) • τ (Y a).1 (𝟙 _)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sq]
        nth_rewrite 1 [step1 a]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [nsmul_eq_mul]
        ring
    _ = ∑ i, τ (X i) (𝟙 _) *
          ∑ a, Module.finrank k (X i ⟶ (Y a).1) • τ (Y a).1 (𝟙 _) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i, τ (X i) (𝟙 _) * (τ (X i) (𝟙 _) * ∑ j, τ (X j) (𝟙 _) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← step3 i, step2 i]
    _ = _ := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

end Count

section Simples

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable [∀ i, HasBiproduct (summand X X' (X i))] (h : IsSplitSemisimple k X) [RigidCategory C]

/-- Every nonzero object of the centre receives a nonzero morphism from the induction of a
member of the family. -/
theorem exists_induction_hom_ne_zero' (A : Center C) (hA : 𝟙 A ≠ 0) :
    ∃ (i : ι) (Ψ : induction X' (X i) h ⟶ A), Ψ ≠ 0 := by
  have hA' : 𝟙 A.1 ≠ 0 := fun h0 =>
    hA (Center.Hom.ext (h0.trans (CatLib.TensorCategory.center_zero_f A A).symm))
  obtain ⟨i, Ψ, hΨ⟩ := exists_induction_hom_ne_zero X' h A hA'
  exact ⟨i, Ψ, fun h0 =>
    hΨ ((congrArg Center.Hom.f h0).trans (CatLib.TensorCategory.center_zero_f _ _))⟩

include h in
/-- **Dimension of the centre.** Let `Y` be a finite split semisimple family of nonzero objects
of the centre and `τ` a cyclic additive function on endomorphisms of `C` which is
multiplicative on identities of tensor products and takes the same value on the identities of
`X i` and of its dual. Then the sum of the squares of the dimensions of the `Y a` is the square
of the sum of the squares of the dimensions of the `X i`. -/
theorem sum_sq_cyclic_id_center_of_isSplitSemisimple (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    {A : Type*} [Fintype A] (Y : A → Center C) (hY : IsSplitSemisimple k Y)
    (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (τ : ∀ B : C, (B ⟶ B) → k) (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (hmul : ∀ B B' : C, τ (B ⊗ B') (𝟙 _) = τ B (𝟙 B) * τ B' (𝟙 B'))
    (hdual : ∀ i, τ (X' i) (𝟙 _) = τ (X i) (𝟙 _)) :
    ∑ a, τ (Y a).1 (𝟙 _) ^ 2 = (∑ i, τ (X i) (𝟙 _) ^ 2) ^ 2 :=
  sum_sq_cyclic_id_center X' h Y τ h0 hY.orth hY.scalar hY0 (fun _ => hY.decomp _) hzero hadd
    hcyc hmul hdual

end Simples

section ScalarDim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable [RigidCategory C] [PivotalStructure C] [TraceSpherical C] [HasFiniteBiproducts C]

/-- **Dimension of the centre of a spherical category.** The sum of the squares of the scalar
dimensions of a finite split semisimple family of the centre is the square of the sum of the
squares of the scalar dimensions of a finite split semisimple family of the category. -/
theorem sum_sq_scalarDim_center (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {ι : Type w} [Fintype ι] {X : ι → C} (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    {A : Type*} [Fintype A] (Y : A → Center C) (hY : IsSplitSemisimple k Y)
    (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) :
    ∑ a, ChosenPivotal.scalarRightDim k (Y a).1 ^ 2 =
      (∑ i, ChosenPivotal.scalarRightDim k (X i) ^ 2) ^ 2 :=
  sum_sq_cyclic_id_center_of_isSplitSemisimple (fun i => ((X i)ᘁ : C)) h h0 Y hY hY0
    (fun _ f => ChosenPivotal.scalarRightTrace k f) (ChosenPivotal.scalarRightTrace_zero k)
    (fun _ f g => ChosenPivotal.scalarRightTrace_add k hunit f g)
    (fun _ _ f g => ChosenPivotal.scalarRightTrace_comp_comm k f g)
    (fun B B' => ChosenPivotal.scalarRightDim_tensor k hunit B B')
    (fun i => ChosenPivotal.scalarRightDim_rightDual_of_isSpherical k hunit (X i))

end ScalarDim

section PivotalMates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
variable [RightRigidCategory C] [PivotalStructure C]
variable {ι : Type w} (X : ι → C) (V : C)

attribute [local instance] ChosenPivotal.leftDualPairing

variable [HasBiproduct (summand X (fun i => ((X i)ᘁ : C)) V)]

end PivotalMates

end CenterInduction
