/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:42:00 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Koszul
public import CatLib.TensorCategory.Tannaka.Reconstruction

/-! # Super fiber functors and representations of a group with parity

The parity of a super fiber functor `F` is a tensor automorphism `z`
with `z² = 1`. Compatibility with the symmetry uses the Koszul sign.
When the parity endomorphisms lift to the source, the ordinary flip
lifts as well and `z` lies in the center of `Aut⊗(F)`. Thus the comparison
functor gives an equivalence with `Rep(G,u)` for a central involution `u`.

See Deligne, *Catégories tensorielles* (2002), §0, and
Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §9.11.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe w u v

/-- A central element `u` with `u² = 1` gives parity `X ↦ ρ_X(u)`
on the category of group actions in any monoidal category. -/
def groupParity (V : Type*) [Category* V] [MonoidalCategory V] {G : Type*} [Group G]
    (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1) : Parity (Action V G) where
  app X := ⟨(X.ρ u).asHom, fun g => by
    have e := congrArg X.ρ (hu g).symm
    rw [map_mul, map_mul] at e
    exact congrArg End.asHom e⟩
  natural f := Action.hom_ext _ _ (f.comm u).symm
  square X := Action.hom_ext _ _ (congrArg End.asHom (show X.ρ u * X.ρ u = 1 by
    rw [← map_mul, sq, map_one]))
  tensor X Y := Action.hom_ext _ _ rfl

/-- The symmetry on `Repₖ(G,u)`, with parity `ρ(u)` on every representation. -/
@[instance_reducible] def representationSymmetry (k : Type w) [Field k] [NeZero (2 : k)]
    {G : Type w} [Group G] (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1) :
    SymmetricCategory (FDRep k G) :=
  (groupParity (FGModuleCat k) u hu sq).koszul k

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {F : C ⥤ ModuleCat.{w} k} [F.Monoidal]

/-- An exact faithful tensor functor into finite super vector spaces,
written as a vector-valued functor with a parity automorphism `z`.
The crossing on homogeneous vectors is `x ⊗ y ↦ (−1)^(|x||y|) y ⊗ x`. -/
structure IsSuperFiberFunctor (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] (z : TensorAut F) :
    Prop extends IsFiberFunctorBase k F where
  square : z * z = 1
  braided : ∀ X Y, μ F X Y ≫ F.map (β_ X Y).hom =
    (Parity.sign k (z.asIso.hom.hom.app X) (z.asIso.hom.hom.app Y) ≫
      (β_ (F.obj X) (F.obj Y)).hom) ≫ μ F Y X

/-- The parity operator on each `F(X)` comes from a morphism of `X`. -/
def LiftsParity (z : TensorAut F) : Prop :=
  ∀ X, ∃ p : X ⟶ X, F.map p = z.asIso.hom.hom.app X

variable {z : TensorAut F}

namespace IsSuperFiberFunctor
variable (h : IsSuperFiberFunctor F z)

include h in
theorem square_app (X : C) : z.asIso.hom.hom.app X ≫ z.asIso.hom.hom.app X = 𝟙 _ :=
  congrArg (fun g : TensorAut F => g.asIso.hom.hom.app X) h.square

omit [Abelian C] [Linear k C] [BraidedCategory C] in
/-- Tensor automorphisms commute with every lifted parity operator by naturality. -/
theorem central (lift : LiftsParity z) (g : TensorAut F) : g * z = z * g := by
  apply Aut.ext
  apply Iso.ext
  apply LaxMonoidalFunctor.hom_ext
  apply NatTrans.ext
  funext X
  obtain ⟨p,hp⟩ := lift X
  change z.asIso.hom.hom.app X ≫ g.asIso.hom.hom.app X =
    g.asIso.hom.hom.app X ≫ z.asIso.hom.hom.app X
  rw [← hp]
  exact g.asIso.hom.hom.naturality p

include h in
/-- Cancelling the lifted Koszul sign turns the super crossing into the ordinary flip. -/
theorem liftsFlip [NeZero (2 : k)] (lift : LiftsParity z) : LiftsFlip F := by
  let := h.linear
  let := h.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  intro X Y
  obtain ⟨p,hp⟩ := lift X
  obtain ⟨q,hq⟩ := lift Y
  refine ⟨Parity.sign k p q ≫ (β_ X Y).hom, ?_⟩
  rw [F.map_comp, ← Category.assoc, Parity.map_sign, hp, hq, Category.assoc, h.braided,
    ← Category.assoc, ← Category.assoc, Parity.sign_square _ _ _ (h.square_app X) (h.square_app Y)]
  exact congrArg (· ≫ μ F Y X) (Category.id_comp (β_ (F.obj X) (F.obj Y)).hom)

variable {G : Type w} [Group G] (e : G ≃* TensorAut F)

/-- The comparison to `Rep(G,u)` preserves the Koszul braiding when `e(u) = z`. -/
@[instance_reducible] def comparison_braided [NeZero (2 : k)] (u : G) (hu : ∀ g, g * u = u * g)
    (sq : u * u = 1) (hu' : e u = z) :
    letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
    (comparison e.toMonoidHom h.finite).Braided := by
  letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
  refine { braided := fun X Y => ?_ }
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  change μ F X Y ≫ F.map (β_ X Y).hom =
    (Parity.sign k ((e u).asIso.hom.hom.app X) ((e u).asIso.hom.hom.app Y) ≫
      (β_ (F.obj X) (F.obj Y)).hom) ≫ μ F Y X
  rw [hu', h.braided]

variable [IsAlgClosed k] [CharZero k] [FiniteAbelianCategory k C] [RightRigidCategory C]

include h in
/-- Super-Tannakian reconstruction with lifted parity. The central element
acts as the given parity, and the underlying functor of the equivalence recovers `F`. -/
theorem reconstruct_of_lift (lift : LiftsParity z) (ss : ∀ X : C, IsFiniteSemisimple X) :
    ∃ (G : Type w) (_ : Group G), Finite G ∧
      ∃ (e : G ≃* TensorAut F) (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1),
        e u = z ∧
        letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
        ∃ E : LinearBraidedEquivalence k C (FDRep k G),
          E.equiv.functor ⋙ Action.forget (FGModuleCat k) G ⋙ (ModuleCat.isFG k).ι = F := by
  obtain ⟨H,i,fin,⟨e⟩⟩ := exists_group (F := F) h.toIsFiberFunctorBase
  let u := e.symm z
  have hu : ∀ g, g * u = u * g := fun g => e.injective (by
    rw [map_mul, map_mul, show e u = z from e.apply_symm_apply z, central lift (e g)])
  have sq : u * u = 1 := by rw [← map_mul, h.square, map_one]
  refine ⟨H,i,fin,e,u,hu,sq,e.apply_symm_apply z,?_⟩
  let : BraidedCategory (FDRep k H) := (representationSymmetry k u hu sq).toBraidedCategory
  let r := Classical.choice (Representative.exists_of_fiber F h.toIsFiberFunctorBase)
  let := r.comparison_isEquivalence e h.toIsFiberFunctorBase (h.liftsFlip lift) ss
  let := h.linear
  let := h.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨{ equiv := (comparison e.toMonoidHom h.finite).asEquivalence
           braided := h.comparison_braided e u hu sq (e.apply_symm_apply z)
           additive := inferInstanceAs (comparison e.toMonoidHom h.finite).Additive
           linear := inferInstanceAs ((comparison e.toMonoidHom h.finite).Linear k) }, rfl⟩

end IsSuperFiberFunctor
end CatLib.Tannaka
