/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:17:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.PeriodPair
public import CatLib.TensorCategory.Center.FactorizableCenter
public import CatLib.TensorCategory.Exactness.TensorImages
public import CatLib.CategoryTheory.Abelian.DelignePresentation

/-! # Braiding periods of a factorizable category and its center -/

public section
namespace CatLib.BraidingPeriod
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
  [FiniteTensorCategory k C]

section
variable [BraidedCategory C] {P : Type (u+1)} [Category.{u} P] [FiniteTensorCategory k P]
  (T : DeligneTensorProduct.{u,u+1} k C C P)

omit [IsAlgClosed k] in
theorem pair_epi (e : IsFactorizable k C T) (Z : Center C) :
    ∃ (p : C × C) (f : (pairFunctor C).obj p ⟶ Z), Epi f := by
  let F := centerLift k C T
  let : F.IsEquivalence := e
  obtain ⟨x,f,hf⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) (F.objPreimage Z))
  let i : F.obj (T.tensor.obj.obj x) ≅ (pairFunctor C).obj x := (T.liftIso (centralPairBilinear k C)).app x
  exact ⟨x,i.inv ≫ F.map f ≫ (F.objObjPreimageIso Z).hom, inferInstance⟩

omit [IsAlgClosed k] in
/-- A bound m on the factor gives the explicit bound 2m−1 on its center. -/
theorem factorizable (e : IsFactorizable k C T) {n m : ℕ} (h : Holds C n m) :
    Holds (Center C) n (m+m-1) := by
  let := centerRigid (C := C)
  let := CentralEnd.finiteTensor k C
  intro Z W
  obtain ⟨X,f,hf⟩ := pair_epi k C T e Z
  obtain ⟨Y,g,hg⟩ := pair_epi k C T e W
  have : Epi (f ⊗ₘ g) := MultiringCategory.epi_tensorHom k f g
  apply of_epi f g
  have l (Y : C) : (Prod.sectL C Y ⋙ pairFunctor C).Additive := by
    constructor
    intro A B a b
    apply Center.ext
    change (a+b) ⊗ₘ 𝟙 Y = (a ⊗ₘ 𝟙 Y) + (b ⊗ₘ 𝟙 Y)
    simp
  have r (X : C) : (Prod.sectR X C ⋙ pairFunctor C).Additive := by
    constructor
    intro A B a b
    apply Center.ext
    change 𝟙 X ⊗ₘ (a+b) = (𝟙 X ⊗ₘ a) + (𝟙 X ⊗ₘ b)
    simp
  exact @pair C C (Center C) _ _ _ _ _ _ _ _ _ _ (reverseBraiding C) _
    (pairFunctor C) (pairFunctorBraided C) l r n m m h ((reverse_iff n m).mp h) X Y

omit [IsAlgClosed k] in
theorem of_center {n m : ℕ} (h : Holds (Center C) n m) : Holds C n m := by
  have : (Center.ofBraided C).Additive := ⟨fun {_ _ _ _} => Center.ext _ _ rfl⟩
  have : (Center.ofBraided C).Faithful := ⟨fun e => congrArg Center.Hom.f e⟩
  exact reflect (Center.ofBraided C) h

end

theorem double_center {n m : ℕ} (h : Holds (Center C) n m) :
    letI := CentralEnd.finiteTensor k C
    Holds (Center (Center C)) n (m+m-1) := by
  let := CentralEnd.finiteTensor k C
  obtain ⟨P,c,f,T,_,e⟩ := exists_factorizable_center k C
  exact factorizable k (Center C) T e h

end CatLib.BraidingPeriod
