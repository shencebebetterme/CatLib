/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.DeligneGaussSum
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Ring

@[expose] public section
open CatLib
/-! # The Deligne product of two pre-modular categories is pre-modular -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

section Additive

variable {E : Type u₃} [Category.{v} E] [Preadditive E] [MonoidalCategory E]

omit [MonoidalCategory E] in
/-- A left adjoint between preadditive categories, the source having binary biproducts, is
additive. -/
theorem additive_of_isLeftAdjoint {E' : Type*} [Category E'] [Preadditive E']
    [HasBinaryBiproducts E] (F : E ⥤ E') [F.IsLeftAdjoint] : F.Additive := by
  have : PreservesColimitsOfSize.{0, 0} F :=
    (Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

/-- In a rigid monoidal preadditive category with binary biproducts the tensor product is
additive in each variable: tensoring with an object on either side is a left adjoint. -/
theorem monoidalPreadditive_of_rigid [RigidCategory E] [HasBinaryBiproducts E] :
    MonoidalPreadditive E := by
  have hL : ∀ X : E, (tensorLeft X).Additive := fun X => by
    have : (tensorLeft X).IsLeftAdjoint := ⟨_, ⟨tensorLeftAdjunction (ᘁX) X⟩⟩
    exact additive_of_isLeftAdjoint _
  have hR : ∀ X : E, (tensorRight X).Additive := fun X => by
    have : (tensorRight X).IsLeftAdjoint := ⟨_, ⟨tensorRightAdjunction X Xᘁ⟩⟩
    exact additive_of_isLeftAdjoint _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z
    exact (tensorLeft X).map_zero Y Z
  · intro X Y Z
    exact (tensorRight X).map_zero Y Z
  · intro X Y Z f g
    exact (tensorLeft X).map_add
  · intro X Y Z f g
    exact (tensorRight X).map_add

end Additive

section Cover

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- Every object `Z` of a Deligne product is a finite direct sum of objects `T (X, Y)`, in
the form of a partition of the identity: there are finitely many morphisms
`π i : Z ⟶ T (X i, Y i)` and `ι i : T (X i, Y i) ⟶ Z` with `∑ i, π i ≫ ι i = 𝟙 Z`. -/
theorem IsDeligneProduct.exists_sum_comp_eq_id (h : IsDeligneProduct k T) (Z : E) :
    ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D) (π : ∀ i, Z ⟶ T.obj (X i, Y i))
      (ι : ∀ i, T.obj (X i, Y i) ⟶ Z), ∑ i, π i ≫ ι i = 𝟙 Z := by
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_biproduct Z
  refine ⟨n, X, Y, fun i => e.inv ≫ b.π i, fun i => b.ι i ≫ e.hom, ?_⟩
  have h1 : ∀ i, (e.inv ≫ b.π i) ≫ b.ι i ≫ e.hom = e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom := fun i => by
    simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]

end Cover

section Linear

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E}

namespace IsDeligneProduct

omit [Linear k E] in
/-- Two morphisms out of a tensor product agree if they agree on the tensor products of the
members of covers of the two factors. -/
theorem tensor_hom_ext_of_cover [MonoidalPreadditive E] {Z Z' W : E} {n m : ℕ} {S : Fin n → E}
    {S' : Fin m → E} (ι : ∀ a, S a ⟶ Z) (π : ∀ a, Z ⟶ S a) (h : ∑ a, π a ≫ ι a = 𝟙 Z)
    (ι' : ∀ b, S' b ⟶ Z') (π' : ∀ b, Z' ⟶ S' b) (h' : ∑ b, π' b ≫ ι' b = 𝟙 Z')
    {f g : Z ⊗ Z' ⟶ W} (hfg : ∀ a b, (ι a ⊗ₘ ι' b) ≫ f = (ι a ⊗ₘ ι' b) ≫ g) : f = g := by
  have key : 𝟙 (Z ⊗ Z') = ∑ a, ∑ b, (π a ⊗ₘ π' b) ≫ (ι a ⊗ₘ ι' b) := by
    calc 𝟙 (Z ⊗ Z') = (𝟙 Z ⊗ₘ 𝟙 Z') := by simp
      _ = ((∑ a, π a ≫ ι a) ⊗ₘ (∑ b, π' b ≫ ι' b)) := by rw [h, h']
      _ = _ := by
        rw [sum_tensor]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [tensor_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp
  rw [← Category.id_comp f, ← Category.id_comp g, key]
  simp only [Preadditive.sum_comp, Category.assoc, hfg]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- On the objects `T (A, B)`, whiskering on the left is linear. -/
theorem whiskerLeft_smul_id_map [T.Monoidal] (hT : IsDeligneProduct k T) (A A' : C) (B B' : D)
    (r : k) :
    T.obj (A, B) ◁ (r • 𝟙 (T.obj (A', B'))) = r • 𝟙 (T.obj (A, B) ⊗ T.obj (A', B')) := by
  have h1 : r • 𝟙 (T.obj (A', B')) = T.map (Prod.mkHom (r • 𝟙 A') (𝟙 B')) := by
    have := hT.map_smul_id_smul_id r 1 A' B'
    rw [one_smul, mul_one] at this
    exact this.symm
  have h2 : T.obj (A, B) ◁ T.map (Prod.mkHom (r • 𝟙 A') (𝟙 B')) =
      μ T (A, B) (A', B') ≫ T.map ((A, B) ◁ Prod.mkHom (r • 𝟙 A') (𝟙 B')) ≫
        δ T (A, B) (A', B') := by
    rw [← μ_natural_right_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have h3 : (A, B) ◁ Prod.mkHom (r • 𝟙 A') (𝟙 B') =
      Prod.mkHom (r • 𝟙 (A ⊗ A')) (𝟙 (B ⊗ B')) := by
    change Prod.mkHom (A ◁ (r • 𝟙 A')) (B ◁ 𝟙 B') = _
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, whiskerLeft_id]
  have h4 : T.map (Prod.mkHom (r • 𝟙 (A ⊗ A')) (𝟙 (B ⊗ B'))) =
      r • 𝟙 (T.obj ((A, B) ⊗ (A', B'))) := by
    have := hT.map_smul_id_smul_id r 1 (A ⊗ A') (B ⊗ B')
    rw [one_smul, mul_one] at this
    exact this
  rw [h1, h2, h3, h4, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.μ_δ]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- On the objects `T (A, B)`, whiskering on the right is linear. -/
theorem smul_id_map_whiskerRight [T.Monoidal] (hT : IsDeligneProduct k T) (A A' : C) (B B' : D)
    (r : k) :
    (r • 𝟙 (T.obj (A, B))) ▷ T.obj (A', B') = r • 𝟙 (T.obj (A, B) ⊗ T.obj (A', B')) := by
  have h1 : r • 𝟙 (T.obj (A, B)) = T.map (Prod.mkHom (r • 𝟙 A) (𝟙 B)) := by
    have := hT.map_smul_id_smul_id r 1 A B
    rw [one_smul, mul_one] at this
    exact this.symm
  have h2 : T.map (Prod.mkHom (r • 𝟙 A) (𝟙 B)) ▷ T.obj (A', B') =
      μ T (A, B) (A', B') ≫ T.map (Prod.mkHom (r • 𝟙 A) (𝟙 B) ▷ (A', B')) ≫
        δ T (A, B) (A', B') := by
    rw [← μ_natural_left_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have h3 : Prod.mkHom (r • 𝟙 A) (𝟙 B) ▷ (A', B') =
      Prod.mkHom (r • 𝟙 (A ⊗ A')) (𝟙 (B ⊗ B')) := by
    change Prod.mkHom ((r • 𝟙 A) ▷ A') (𝟙 B ▷ B') = _
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, id_whiskerRight]
  have h4 : T.map (Prod.mkHom (r • 𝟙 (A ⊗ A')) (𝟙 (B ⊗ B'))) =
      r • 𝟙 (T.obj ((A, B) ⊗ (A', B'))) := by
    have := hT.map_smul_id_smul_id r 1 (A ⊗ A') (B ⊗ B')
    rw [one_smul, mul_one] at this
    exact this
  rw [h1, h2, h3, h4, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.μ_δ]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The tensor product of a Deligne product of two monoidal linear categories, along a
monoidal functor, is linear in each variable. -/
theorem monoidalLinear [T.Monoidal] [MonoidalPreadditive E] (hT : IsDeligneProduct k T) :
    MonoidalLinear k E := by
  have hL : ∀ (X Y : E) (r : k), X ◁ (r • 𝟙 Y) = r • 𝟙 (X ⊗ Y) := by
    intro X Y r
    obtain ⟨n, A, B, π, ι, h⟩ := hT.exists_sum_comp_eq_id X
    obtain ⟨m, A', B', π', ι', h'⟩ := hT.exists_sum_comp_eq_id Y
    refine tensor_hom_ext_of_cover ι π h ι' π' h' fun a b => ?_
    calc (ι a ⊗ₘ ι' b) ≫ X ◁ (r • 𝟙 Y)
        = ι a ▷ _ ≫ X ◁ ((r • 𝟙 _) ≫ ι' b) := by
          rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
            Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      _ = T.obj (A a, B a) ◁ (r • 𝟙 (T.obj (A' b, B' b))) ≫ (ι a ⊗ₘ ι' b) := by
          rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, MonoidalCategory.tensorHom_def]
      _ = (ι a ⊗ₘ ι' b) ≫ (r • 𝟙 (X ⊗ Y)) := by
          rw [hT.whiskerLeft_smul_id_map, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
            Category.comp_id]
  have hR : ∀ (X Y : E) (r : k), (r • 𝟙 X) ▷ Y = r • 𝟙 (X ⊗ Y) := by
    intro X Y r
    obtain ⟨n, A, B, π, ι, h⟩ := hT.exists_sum_comp_eq_id X
    obtain ⟨m, A', B', π', ι', h'⟩ := hT.exists_sum_comp_eq_id Y
    refine tensor_hom_ext_of_cover ι π h ι' π' h' fun a b => ?_
    calc (ι a ⊗ₘ ι' b) ≫ (r • 𝟙 X) ▷ Y
        = _ ◁ ι' b ≫ ((r • 𝟙 _) ≫ ι a) ▷ Y := by
          rw [MonoidalCategory.tensorHom_def', Category.assoc, ← MonoidalCategory.comp_whiskerRight,
            Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      _ = (r • 𝟙 (T.obj (A a, B a))) ▷ T.obj (A' b, B' b) ≫ (ι a ⊗ₘ ι' b) := by
          rw [MonoidalCategory.comp_whiskerRight, whisker_exchange_assoc, MonoidalCategory.tensorHom_def']
      _ = (ι a ⊗ₘ ι' b) ≫ (r • 𝟙 (X ⊗ Y)) := by
          rw [hT.smul_id_map_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
            Category.comp_id]
  refine ⟨fun X Y Z r f => ?_, fun r Y Z f X => ?_⟩
  · rw [← Category.id_comp f, ← Linear.smul_comp, MonoidalCategory.whiskerLeft_comp, hL,
      Linear.smul_comp, Category.id_comp, Category.id_comp]
  · rw [← Category.id_comp f, ← Linear.smul_comp, MonoidalCategory.comp_whiskerRight, hR,
      Linear.smul_comp, Category.id_comp, Category.id_comp]

end IsDeligneProduct

end Linear

section Unit

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E}

/-- The endomorphisms of the unit object of a Deligne product, along a monoidal functor, are
the scalars when those of the unit objects of the two factors are. -/
theorem IsDeligneProduct.bijective_algebraMap_end_unit [T.Monoidal] (hT : IsDeligneProduct k T)
    (hC : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hD : Function.Bijective (algebraMap k (End (𝟙_ D)))) :
    Function.Bijective (algebraMap k (End (𝟙_ E))) := by
  have hC' : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C) := fun f => by
    obtain ⟨c, hc⟩ := hC.2 (End.of f)
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one] at hc; exact (congrArg End.asHom hc).symm⟩
  have hD' : ∀ g : 𝟙_ D ⟶ 𝟙_ D, ∃ c : k, g = c • 𝟙 (𝟙_ D) := fun g => by
    obtain ⟨c, hc⟩ := hD.2 (End.of g)
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one] at hc; exact (congrArg End.asHom hc).symm⟩
  have hne : 𝟙 (T.obj (𝟙_ C, 𝟙_ D)) ≠ 0 :=
    hT.id_ne_zero (id_ne_zero_of_bijective_algebraMap hC) (id_ne_zero_of_bijective_algebraMap hD)
  have hne' : 𝟙 (𝟙_ E) ≠ 0 := fun h0 => hne <| by
    have h1 : 𝟙 (T.obj (𝟙_ C, 𝟙_ D)) = η T ≫ 𝟙 (𝟙_ E) ≫ ε T := by
      rw [Category.id_comp]
      exact (Functor.Monoidal.η_ε T).symm
    rw [h1, h0, zero_comp, comp_zero]
  refine ⟨fun a b hab => ?_, fun f => ?_⟩
  · by_contra hne2
    have h1 : (a - b) • 𝟙 (𝟙_ E) = 0 := by
      rw [sub_smul]
      have h2 : a • 𝟙 (𝟙_ E) = b • 𝟙 (𝟙_ E) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hab
        exact congrArg End.asHom hab
      rw [h2, sub_self]
    exact hne' ((smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne2))
  · obtain ⟨c, hc⟩ := hT.exists_eq_smul_id hC' hD' (η T ≫ f.asHom ≫ ε T)
    refine ⟨c, End.ext ?_⟩
    have h1 : f.asHom = ε T ≫ (η T ≫ f.asHom ≫ ε T) ≫ η T := by
      simp only [Category.assoc, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η_assoc,
        Category.comp_id]
    have h2 : ε T ≫ 𝟙 (T.obj (𝟙_ C, 𝟙_ D)) ≫ η T = 𝟙 (𝟙_ E) :=
      (congrArg (ε T ≫ ·) (Category.id_comp (η T))).trans (Functor.Monoidal.ε_η T)
    rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom, h1, hc, Linear.smul_comp, Linear.comp_smul, h2]

end Unit

section Premodular

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

omit [BraidedCategory C] [RightRigidCategory C] [BraidedCategory D] [RightRigidCategory D] in
/-- The Deligne product of two fusion categories over an algebraically closed field, along a
monoidal functor to a braided category with duals, is a fusion category. -/
theorem isFusion_of_isDeligneProduct [AdmitsFusion k C] [AdmitsFusion k D]
    (hT : IsDeligneProduct k T) : AdmitsFusion k E := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_admits k D
  have := AdmitsLocallyFinite.hasKernels k C
  have := AdmitsLocallyFinite.hasKernels k D
  have oC : HomOrthogonal (fun a : SimpleClass C => a.rep) := SimpleClass.homOrthogonal_out
  have oD : HomOrthogonal (fun a : SimpleClass D => a.rep) := SimpleClass.homOrthogonal_out
  have sC : ∀ (a : SimpleClass C) (f : a.rep ⟶ a.rep), ∃ c : k, f = c • 𝟙 a.rep := fun a f =>
    AdmitsLocallyFinite.exists_eq_smul_id_of_simple k a.rep inferInstance f
  have sD : ∀ (a : SimpleClass D) (f : a.rep ⟶ a.rep), ∃ c : k, f = c • 𝟙 a.rep := fun a f =>
    AdmitsLocallyFinite.exists_eq_smul_id_of_simple k a.rep inferInstance f
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.rep, p.2.rep)
  have o : HomOrthogonal S := hT.homOrthogonal oC oD
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id (sC p.1) (sD p.2)
  have hdec : ∀ Z : E, Nonempty (Semisimple.Decomposition S Z) :=
    hT.nonempty_decomposition oC oD sC sD (nonempty_decomposition_out k)
      (nonempty_decomposition_out k)
  have := hT.hasFiniteBiproducts
  have : HasBinaryBiproducts E := hasBinaryBiproducts_of_finite_biproducts E
  let _ : RigidCategory E := BraidedCategory.rigidCategoryOfRightRigidCategory
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := D)
  have hadd : MonoidalPreadditive E := monoidalPreadditive_of_rigid
  have hlin : MonoidalLinear k E := hT.monoidalLinear
  refine SemisimpleAbelian.isFusion_of_split_family k S hs (fun i j hij f => o.eq_zero hij f)
    (fun Z => ?_) ⟨inferInstance⟩ hadd hlin
    (hT.bijective_algebraMap_end_unit AdmitsTensor.unit_scalars AdmitsTensor.unit_scalars)
  obtain ⟨DZ⟩ := hdec Z
  obtain ⟨b, hb, hbil⟩ := DZ.exists_bicone
  exact ⟨DZ.n, DZ.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩

end Premodular

end CatLib.TensorCategory
