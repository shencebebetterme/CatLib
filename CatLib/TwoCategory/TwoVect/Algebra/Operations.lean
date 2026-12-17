/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:53:57 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra.Basic

/-! # Binary and nullary operations on 2-vector spaces

The Deligne universal property extends a separately linear bifunctor
to a multiplication 1-cell. Evaluation at the one-dimensional vector
space is an equivalence on linear functors out of Vect. In particular
both lifts are unique up to compatible invertible 2-cells.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  (X : TwoVect.{u,u+1} k)

/-- Evaluate a 1-cell from vector spaces at the line `k`. -/
def lineEvaluation : (vect k ⟶ X) ⥤ X.carrier where
  obj := onLine
  map η := η.hom.app (FGModuleCat.of k k)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Linear functors out of vector spaces and transformations between
them are determined by their values at the line. -/
def lineEquivalence : (vect k ⟶ X) ≌ X.carrier := by
  classical
  let V := vect k
  let L : V := FGModuleCat.of k k
  letI : Simple L := FiniteVectorSpaces.simple_line k
  let j := SimpleClass.of L
  have eq (i : SimpleClass V) : i = j := FiniteVectorSpaces.simpleClass_eq_line k i
  let E := evaluationEquivalence (split_of_isAlgClosed V k) X
  let P := Pi.eval (fun _ : SimpleClass V => X.carrier) j
  letI : P.IsEquivalence := {
    faithful := ⟨fun {F G f g} h => funext fun i => by
      rw [eq i]
      exact h⟩
    full := ⟨fun {F G} t => by
      let z : ∀ i, F i ⟶ G i := fun _ => 0
      exact ⟨Function.update z j t, Function.update_self _ _ _⟩⟩
    essSurj := ⟨fun Y => ⟨fun _ => Y, ⟨Iso.refl Y⟩⟩⟩ }
  let e : E.functor ⋙ P ≅ lineEvaluation X :=
    NatIso.ofComponents (fun F => F.obj.mapIso (SimpleClass.repOfIso L))
      (fun η => (η.hom.naturality (SimpleClass.repOfIso L).hom).symm)
  letI := Functor.isEquivalence_of_iso e
  exact (lineEvaluation X).asEquivalence

variable [MonoidalCategory X.carrier] [MonoidalPreadditive X.carrier] [MonoidalLinear k X.carrier]

/-- The tensor bifunctor is right exact in each variable by semisimplicity. -/
def tensorBilinear : RightExactBilinearFunctor k X X X := by
  letI (x : X) := projective_of_semisimple X.semisimple x
  refine ⟨MonoidalCategory.tensor X.carrier, fun y => ?_, fun x => ?_⟩
  · let F := Prod.sectL X.carrier y ⋙ MonoidalCategory.tensor X.carrier
    let : F.Additive := ⟨fun {_ _ f g} => by
      change (f + g) ⊗ₘ 𝟙 y = f ⊗ₘ 𝟙 y + g ⊗ₘ 𝟙 y
      simp⟩
    exact ⟨(exact_of_all_projective F).2, ⟨fun f r => by
      change (r • f) ⊗ₘ 𝟙 y = r • (f ⊗ₘ 𝟙 y)
      simp⟩⟩
  · let F := Prod.sectR x X.carrier ⋙ MonoidalCategory.tensor X.carrier
    let : F.Additive := ⟨fun {_ _ f g} => by
      change 𝟙 x ⊗ₘ (f + g) = 𝟙 x ⊗ₘ f + 𝟙 x ⊗ₘ g
      simp⟩
    exact ⟨(exact_of_all_projective F).2, ⟨fun f r => by
      change 𝟙 x ⊗ₘ (r • f) = r • (𝟙 x ⊗ₘ f)
      simp⟩⟩

/-- Multiplication on the Deligne square induced by the tensor bifunctor. -/
def liftedMul : TwoVect.tensor X X ⟶ X :=
  (tensorHomEquivalence X X X).inverse.obj (tensorBilinear X)

/-- The multiplication acts by the old tensor product on exterior pairs. -/
def liftedMulIso : (onPairs (liftedMul X)).obj ≅ MonoidalCategory.tensor X.carrier :=
  (deligne X X).liftIso (tensorBilinear X)

/-- The linear functor on vector spaces classified by the tensor unit. -/
def liftedUnit : vect k ⟶ X := (lineEquivalence X).inverse.obj (𝟙_ X.carrier)

/-- The value of the unit 1-cell at the line is the tensor unit. -/
def liftedUnitIso : onLine (liftedUnit X) ≅ 𝟙_ X.carrier :=
  (lineEquivalence X).counitIso.app (𝟙_ X.carrier)

end CatLib.TwoCategory.TwoVect
