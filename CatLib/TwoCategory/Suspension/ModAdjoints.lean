/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.CategoryTheory.Semisimple.Abelian.Indecomposable
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.CategoryTheory.Semisimple.Exact
public import CatLib.TensorCategory.Module.SemisimpleCat
public import CatLib.CategoryTheory.Bicategory.AdjunctionMonad
public import CatLib.TensorCategory.ModuleAdjoint.AdjointChain

@[expose] public section
open CatLib
/-!
# Module functors between finite semisimple module categories have adjoints

For a rigid linear monoidal category the adjoints of the functor underlying a module functor
between finite semisimple module categories are module functors and the units and counits are
module transformations (Douglas–Schommer-Pries–Snyder, Lemma 2.2.13). The left adjoint is
obtained in the opposite category, which is finite abelian because a semisimple category has
enough injectives, so no assumption on the universe of the field is needed.

* `CatLib.TensorCategory.isRightAdjoint_of_isSemisimple`: linear functors out of a semisimple finite
  abelian category are right adjoints.
* `CategoryTheory.SemisimpleModuleCat.hasAdjoints`: the adjoints in the bicategory.
-/

universe v u w v₁ u₁

open CategoryTheory Limits

namespace CatLib.TensorCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]

include k in
/-- Every object of a semisimple locally finite category is injective. -/
theorem injective_of_isSemisimple_of_isLocallyFinite (X : C) : Injective X := by
  obtain ⟨a, ha⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  refine ⟨fun {A B} g f _ => ?_⟩
  have : Projective (cokernel f) := AdmitsLocallyFinite.projective k _
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }
  have s : S.Splitting := hS.splittingOfProjective
  exact ⟨s.r ≫ g, by rw [← Category.assoc]; exact (congrArg (· ≫ g) s.f_r).trans (Category.id_comp g)⟩

/-- An additive linear functor out of a finite semisimple abelian category into a finite abelian
category has a left adjoint. -/
theorem isRightAdjoint_of_isSemisimple {M N : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] [AdmitsFiniteAbelian k M] [HasSimpleBiproducts M] [Category.{v} N] [Preadditive N]
    [Linear k N] [AdmitsFiniteAbelian k N] (F : M ⥤ N) [F.Additive] [F.Linear k] :
    F.IsRightAdjoint := by
  obtain ⟨a, ha⟩ := AdmitsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  obtain ⟨b, hb⟩ := AdmitsLocallyFinite.abelian (k := k) (C := N)
  subst hb
  have hinj : EnoughInjectives M := ⟨fun X =>
    ⟨{ J := X, injective := injective_of_isSemisimple_of_isLocallyFinite (k := k) X, f := 𝟙 X }⟩⟩
  have : PreservesFiniteLimits F := (AdmitsLocallyFinite.exact_to_abelian k F).1
  exact AdmitsFiniteAbelian.isRightAdjoint_of_enoughInjectives k M F
    (fun X Y => AdmitsLocallyFinite.finite_hom (k := k) X Y)

end CatLib.TensorCategory

namespace CategoryTheory.SemisimpleModuleCat
set_option backward.isDefEq.respectTransparency false

open MonoidalCategory MonoidalRightAction CategoryTheory.Bicategory
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {M N : SemisimpleModuleCat.{v, u} k A}

/-- An adjunction of the functors underlying two module functors, with unit and counit module
transformations, as an adjunction in the bicategory. -/
def adjunctionMk {F : M ⟶ N} {G : N ⟶ M} (adj : F.functor ⊣ G.functor)
    (hη : ∀ m (a : A), adj.unit.app m ⊵ᵣ a ≫ μᵣ G.functor (F.functor.obj m) a ≫
      G.functor.map (μᵣ F.functor m a) = adj.unit.app (m ⊙ᵣ a))
    (hε : ∀ n (a : A), μᵣ F.functor (G.functor.obj n) a ≫ F.functor.map (μᵣ G.functor n a) ≫
      adj.counit.app (n ⊙ᵣ a) = adj.counit.app n ⊵ᵣ a) : Bicategory.Adjunction F G where
  unit := (RightModuleFunctor.homMk adj.unit (fun m a => by
    exact (hη m a).trans (Category.id_comp _).symm) : idHom M ⟶ compHom F G)
  counit := (RightModuleFunctor.homMk adj.counit (fun n a => by
    exact (Category.comp_id _).trans ((hε n a).symm.trans (Category.assoc _ _ _).symm)) : compHom G F ⟶ idHom N)
  left_triangle := by
    rw [Bicategory.leftZigzag_eq]
    refine RightModuleFunctor.hom_ext (NatTrans.ext (funext fun X => ?_))
    change F.functor.map (adj.unit.app X) ≫ 𝟙 _ ≫ adj.counit.app (F.functor.obj X) = 𝟙 _ ≫ 𝟙 _
    simp
  right_triangle := by
    rw [Bicategory.rightZigzag_eq]
    refine RightModuleFunctor.hom_ext (NatTrans.ext (funext fun X => ?_))
    change adj.unit.app (G.functor.obj X) ≫ 𝟙 _ ≫ G.functor.map (adj.counit.app X) = 𝟙 _ ≫ 𝟙 _
    simp

variable [CatLib.AdmitsMultitensor k A]

/-- Every module functor between finite semisimple module categories has a left and a right
adjoint. -/
theorem hasAdjoints (F : M ⟶ N) : HasBothAdjoints F := by
  obtain ⟨rigid⟩ := CatLib.AdmitsMultitensor.hasDuals (k := k) (C := A)
  obtain ⟨hadd, hlin, hcolim⟩ := F.isRightExactLinear
  obtain ⟨G, ⟨adj⟩, hG⟩ :=
    CatLib.AdmitsFiniteAbelian.exists_rightAdjoint_of_isSemisimple (k := k) (F := F.functor) ⟨hadd, hlin, hcolim⟩
  have := CatLib.TensorCategory.isRightAdjoint_of_isSemisimple (k := k) F.functor
  let adj' := Adjunction.ofIsRightAdjoint F.functor
  let L := F.functor.leftAdjoint
  have hLadd : L.Additive := adj'.left_adjoint_additive
  have hLlin : L.Linear k := CatLib.linear_of_right_adjoint k adj'
  let _ : G.RightLinear A := CatLib.TensorCategory.rightAdjointRightLinear adj
  let _ : L.RightLinear A := CatLib.TensorCategory.leftAdjointRightLinear adj'
  let G' : N ⟶ M := RightModuleFunctor.ofFunctor G hG
  let L' : N ⟶ M := ofLinear L
  refine .ofAdjunctions (adjunctionMk (G := G') adj (fun m a => ?_) (fun n a => ?_))
    (adjunctionMk (F := L') adj' (fun n a => ?_) (fun m a => ?_))
  · change adj.unit.app m ⊵ᵣ a ≫ CatLib.TensorCategory.rightAdjointμᵣ adj (F.functor.obj m) a ≫
      G.map (μᵣ F.functor m a) = adj.unit.app (m ⊙ᵣ a)
    rw [← Category.assoc, ← CatLib.TensorCategory.unit_comp_map_δᵣ, Category.assoc, ← G.map_comp,
      δᵣ_comp_μᵣ, G.map_id]
    exact Category.comp_id _
  · change μᵣ F.functor (G.obj n) a ≫ F.functor.map (CatLib.TensorCategory.rightAdjointμᵣ adj n a) ≫
      adj.counit.app (n ⊙ᵣ a) = adj.counit.app n ⊵ᵣ a
    rw [CatLib.TensorCategory.map_rightAdjointμᵣ_comp_counit, μᵣ_comp_δᵣ_assoc]
  · change adj'.unit.app n ⊵ᵣ a ≫ μᵣ F.functor (L.obj n) a ≫ F.functor.map (μᵣ L n a) = _
    rw [← Category.assoc, ← CatLib.TensorCategory.unit_comp_map_leftAdjointδᵣ, Category.assoc,
      ← F.functor.map_comp, ← CatLib.TensorCategory.δᵣ_leftAdjointRightLinear, δᵣ_comp_μᵣ,
      F.functor.map_id]
    exact Category.comp_id _
  · change μᵣ L (F.functor.obj m) a ≫ L.map (μᵣ F.functor m a) ≫
      adj'.counit.app (m ⊙ᵣ a) = adj'.counit.app m ⊵ᵣ a
    rw [CatLib.TensorCategory.map_μᵣ_comp_counit, ← CatLib.TensorCategory.δᵣ_leftAdjointRightLinear,
      μᵣ_comp_δᵣ_assoc]

end CategoryTheory.SemisimpleModuleCat
