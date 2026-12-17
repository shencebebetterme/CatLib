/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:32:01 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Translations

/-! # The coalgebra of transformations between two fiber functors

If `F` is represented by `P`, the coalgebra `G(P)` parametrizes natural
transformations `F ⟶ G`. Its dual is the algebra of functions on the
space of tensor isomorphisms. This is the dual version of the algebra
obtained from the two regular algebras in EGNO 9.9.22(ii).
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

/-- A nonzero finite-dimensional cocommutative coalgebra over an algebraically
closed field has a group-like element, by a residue field of its dual. -/
theorem exists_groupLike {k Q : Type*} [Field k] [IsAlgClosed k] [AddCommGroup Q]
    [Module k Q] [Coalgebra k Q] [Coalgebra.IsCocomm k Q] [FiniteDimensional k Q]
    [Nontrivial Q] : ∃ g : Q, IsGroupLikeElem k g := by
  let A := WithConv (Module.Dual k Q)
  let e := WithConv.linearEquiv k (Module.Dual k Q)
  let : Nontrivial A := e.symm.injective.nontrivial
  let : FiniteDimensional k A := e.symm.finiteDimensional
  obtain ⟨I, hI⟩ := Ideal.exists_maximal A
  let q : k ≃ₐ[k] A ⧸ I := AlgEquiv.ofBijective (Algebra.ofId k _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨g, hg, _⟩ := character_groupLike (q.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k I))
  exact ⟨g, hg⟩

universe w u v
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] (F G : C ⥤ ModuleCat.{w} k) [F.Monoidal] [G.Monoidal]

/-- For each pair of objects there is a *common* morphism which both
functors send to the ordinary flip. A braided structure on the source
is unnecessary. -/
def CommonFlip : Prop :=
  ∀ X Y, ∃ f : X ⊗ Y ⟶ Y ⊗ X,
    μ F X Y ≫ F.map f = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X ∧
    μ G X Y ≫ G.map f = (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X

namespace Representative
variable [Preadditive C] [Linear k C] {F} (r : Representative F)

/-- The second fiber functor applied to the representing comonoid of the first. -/
@[instance_reducible] def mixedCoalgebra : Coalgebra k (G.obj r.P) := by
  let := r.comonoid
  let := Functor.obj.instComonObj r.P G
  exact (CoalgCat.ofComonObj (G.obj r.P)).instCoalgebra

/-- The coproduct is invariant under the common flip. -/
theorem mixed_cocommutative (hf : CommonFlip F G) :
    letI := r.mixedCoalgebra G
    Coalgebra.IsCocomm k (G.obj r.P) := by
  let := r.mixedCoalgebra G
  obtain ⟨f,hf,hg⟩ := hf r.P r.P
  let d := (r.e _).symm ((μ F r.P r.P).hom (r.point ⊗ₜ[k] r.point))
  have df : d ≫ f = d := by
    apply r.hom_ext
    rw [F.map_comp, ModuleCat.comp_apply, r.map_point,
      show r.e _ d = _ from LinearEquiv.apply_symm_apply _ _]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hf) (r.point ⊗ₜ[k] r.point)
  have flip : G.map f ≫ δ G _ _ = δ G r.P r.P ≫ (β_ _ _).hom := by
    apply (cancel_epi (μ G r.P r.P)).mp
    rw [← Category.assoc, hg, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
      Functor.Monoidal.μ_δ_assoc]
  constructor
  change ModuleCat.Hom.hom ((G.map d ≫ δ G r.P r.P) ≫ (β_ _ _).hom) =
    ModuleCat.Hom.hom (G.map d ≫ δ G r.P r.P)
  rw [Category.assoc, ← flip, ← Category.assoc, ← G.map_comp, df]

section
variable [G.Linear k] [G.Additive]

/-- Under the representing isomorphism, `z ∈ G(P)` gives the transformation
sending the vector represented by `f : P ⟶ X` to `G(f)(z)`. -/
def transform (z : G.obj r.P) : F ⟶ G where
  app X := ModuleCat.ofHom {
    toFun := fun x => (G.map ((r.e X).symm x)).hom z
    map_add' := by
      intro x y
      rw [map_add, G.map_add]
      rfl
    map_smul' := by
      intro a x
      rw [map_smul, G.map_smul]
      rfl }
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (G.map ((r.e Y).symm ((F.map f).hom x))).hom z =
      (G.map f).hom ((G.map ((r.e X).symm x)).hom z)
    obtain ⟨g,rfl⟩ := (r.e X).surjective x
    rw [← r.natural, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, G.map_comp]
    rfl

omit [MonoidalCategory C] [F.Monoidal] [G.Monoidal] in
theorem transform_apply (z : G.obj r.P) {X : C} (x : F.obj X) :
    ((r.transform G z).app X).hom x = (G.map ((r.e X).symm x)).hom z := rfl

/-- Tensor products of represented vectors are represented by the diagonal
of the comonoid followed by the tensor product of the two representing maps. -/
theorem tensor_transform (z : G.obj r.P) {X Y : C} (x : F.obj X) (y : F.obj Y) :
    letI := r.mixedCoalgebra G
    (δ G X Y).hom (((r.transform G z).app (X ⊗ Y)).hom ((μ F X Y).hom (x ⊗ₜ[k] y))) =
      TensorProduct.map (G.map ((r.e X).symm x)).hom (G.map ((r.e Y).symm y)).hom
        (Coalgebra.comul z) := by
  let d := (r.e _).symm ((μ F r.P r.P).hom (r.point ⊗ₜ[k] r.point))
  let f := (r.e X).symm x
  let g := (r.e Y).symm y
  have repr : (r.e _).symm ((μ F X Y).hom (x ⊗ₜ[k] y)) = d ≫ (f ⊗ₘ g) := by
    apply (r.e _).injective
    rw [LinearEquiv.apply_symm_apply, r.natural,
      show r.e _ d = _ from LinearEquiv.apply_symm_apply _ _]
    have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (μ_natural F f g))
      (r.point ⊗ₜ[k] r.point)
    change (μ F X Y).hom ((F.map f).hom r.point ⊗ₜ[k] (F.map g).hom r.point) = _ at eq
    rwa [r.map_point, r.map_point, show r.e _ f = x from LinearEquiv.apply_symm_apply _ _,
      show r.e _ g = y from LinearEquiv.apply_symm_apply _ _] at eq
  rw [r.transform_apply G, repr, G.map_comp]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (δ_natural G f g)) ((G.map d).hom z)).symm

/-- A group-like vector defines a monoidal transformation. -/
theorem isMonoidal_transform {g : G.obj r.P}
    (hg : letI := r.mixedCoalgebra G; IsGroupLikeElem k g) :
    NatTrans.IsMonoidal (r.transform G g) where
  unit := by
    apply (cancel_mono (η G)).mp
    rw [Functor.Monoidal.ε_η]
    apply ModuleCat.hom_ext
    apply (LinearMap.ringLmapEquivSelf k k k).injective
    change (η G).hom (((r.transform G g).app _).hom ((ε F).hom (1 : k))) = 1
    rw [r.transform_apply G]
    let := r.mixedCoalgebra G
    exact hg.counit_eq_one
  tensor X Y := by
    apply (cancel_mono (δ G X Y)).mp
    rw [Category.assoc ((r.transform G g).app X ⊗ₘ _), Functor.Monoidal.μ_δ, Category.comp_id]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change (δ G X Y).hom (((r.transform G g).app _).hom ((μ F X Y).hom (x ⊗ₜ[k] y))) =
      ((r.transform G g).app X).hom x ⊗ₜ[k] ((r.transform G g).app Y).hom y
    let := r.mixedCoalgebra G
    rw [r.tensor_transform G, hg.comul_eq_tmul_self, TensorProduct.map_tmul,
      r.transform_apply G, r.transform_apply G]
end
end Representative
end CatLib.Tannaka
