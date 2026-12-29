/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:06:41 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Embedding
public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.TensorCategory.Equivariantization.SimpleCarrier
import CatLib.FusionCategory.Braid.MaximalGauging
import CatLib.FusionCategory.Grading.PrimeSquare
import CatLib.FusionCategory.Grading.TambaraYamagamiModularization

/-! # Recovering the tensor category by a free action on four lines

The quotient by the three central lines has dimension four and is
integral, hence pointed. Every nonunit line occurs in the carrier of the
same equivariant simple, which forces transitivity on the three lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory Finset FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "T" => RankFour.Model.repA4.table
open CategoricalGroupAction EquivariantObject Deequivariantization
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxRecDepth 4400
universe u v
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)

section
variable {D : Type*} [Category* D] [FusionCategory ℂ D]
    [CategoricalGroupAction Three D] [TensorGroupAction ℂ Three D]
    (E : C ≌ EquivariantObject Three D) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear ℂ]
    (kernel : ∀ i : SimpleClass C, IsTensorInvertible i.rep →
      IsSumOfTensorUnits (E.functor.obj i.rep).obj)
include h E

theorem orbit_dimension : fusionGlobalFPDim (C := D) ℂ = 4 := by
  have d := (fusionGlobalFPDim_equivalence ℂ E).trans (EquivariantObject.globalFPDim ℂ Three D)
  rw [total h,card_three] at d
  norm_num at d
  linarith

theorem orbit_pointed : IsPointedTensorCategory (C := D) := by
  let := SimpleClass.fintype ℂ D
  apply FusionGrading.pointed_of_integral_prime_square Nat.prime_two _
    ((integral_iff_of_dominant ℂ _ (CrossedBraiding.dominant_forget E)).mp (integral h))
  rw [orbit_dimension h E]
  norm_num

include kernel in
omit [E.functor.Linear ℂ] in
theorem line_support (X : D) [Simple X] (nx : ¬ Nonempty (X ≅ 𝟙_ D)) :
    ∃ f : X ⟶ (E.functor.obj (e 1).rep).obj, f ≠ 0 := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  obtain ⟨i,f,hf⟩ := TensorConstituents.surjective_of_dominant ℂ _
    (CrossedBraiding.dominant_forget E) (SimpleClass.of X)
  let g := (SimpleClass.repOfIso X).inv ≫ f
  have nz : g ≠ 0 := fun v => hf (by simpa [g] using congrArg ((SimpleClass.repOfIso X).hom ≫ ·) v)
  have eq : i = e 1 := of_not_not fun ne =>
    nx ((kernel i ((invertible_iff h i).mpr ne)).simple nz)
  subst i
  exact ⟨g,nz⟩

include kernel in
omit [E.functor.Linear ℂ] in
theorem line_transitive (X Y : D) [Simple X] [Simple Y]
    (nx : ¬ Nonempty (X ≅ 𝟙_ D)) (ny : ¬ Nonempty (Y ≅ 𝟙_ D)) :
    ∃ g : Three, Nonempty (Y ≅ (act D g).obj X) := by
  let Z := E.functor.obj (e 1).rep
  let : Simple Z := simple_obj E.functor _
  obtain ⟨f,hf⟩ := line_support h E kernel X nx
  exact (exists_nonzero_iff_orbit ℂ (Y := Z) hf Y).mp (line_support h E kernel Y ny)

end

include h in
theorem tensor_descent :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : FusionCategory ℂ D)
      (_ : CategoricalGroupAction Three D) (_ : TensorGroupAction ℂ Three D)
      (E : C ≌ EquivariantObject Three D) (_ : E.functor.Monoidal) (_ : E.functor.Additive)
      (_ : E.functor.Linear ℂ), ∀ i : SimpleClass C, IsTensorInvertible i.rep →
        IsSumOfTensorUnits (E.functor.obj i.rep).obj := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨J,br,add,lin,full,faithful,image⟩ := central_representation h
  let F := J ⋙ Center.forget C
  let := moduleFusion J
  let := Deequivariantization.action F
  let := Deequivariantization.tensorAction J
  let E := centralRecovery J
  let : E.functor.Monoidal := centralRecoveryMonoidal J
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.functor.Linear ℂ := ⟨fun f r => EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f (algebra F).X))⟩
  refine ⟨Modules F,inferInstance,inferInstance,inferInstance,inferInstance,
    E,inferInstance,inferInstance,inferInstance,?_⟩
  intro i inv
  have mem : F.essImage i.rep := by
    rw [show F.essImage = _ from image,← ClosedSimpleClasses.invertibles_property ℂ C,
      ClosedSimpleClasses.simple_rep]
    exact inv
  obtain ⟨V,⟨iso⟩⟩ := mem
  exact ((recoveryRepFrame J).isSumOfTensorUnits V).iso
    ((E.functor ⋙ EquivariantObject.forget Three _).mapIso iso)

end CatLib.RankFour.RepA4
