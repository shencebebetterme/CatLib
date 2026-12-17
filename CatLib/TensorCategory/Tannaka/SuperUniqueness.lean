/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:37:45 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.ParityLift
public import CatLib.TensorCategory.Tannaka.Uniqueness

/-! # Uniqueness of super fiber functors with one lifting (EGNO 9.9.26(ii))

A single lifted parity determines a common ordinary flip. The resulting
monoidal isomorphism of the underlying functors is automatically even
by naturality with respect to the parity morphisms on the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe w u v
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

namespace IsSuperFiberFunctor

section
variable [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    {F : C ⥤ ModuleCat.{w} k} [F.Monoidal] {z : TensorAut F}

/-- Pointwise lifts of parity assemble into a tensor involution by faithfulness. -/
theorem exists_parity (h : IsSuperFiberFunctor F z) (lift : LiftsParity z) :
    ∃ p : Parity C, ∀ X, F.map (p.app X) = z.asIso.hom.hom.app X := by
  let := h.faithful
  choose a ha using lift
  refine ⟨⟨a, ?_, ?_, ?_⟩, ha⟩
  · intro X Y f
    apply F.map_injective
    rw [F.map_comp, F.map_comp, ha, ha]
    exact z.asIso.hom.hom.naturality f
  · intro X
    apply F.map_injective
    rw [F.map_comp, F.map_id, ha]
    exact h.square_app X
  · intro X Y
    apply F.map_injective
    apply (cancel_epi (μ F X Y)).mp
    rw [ha, ← μ_natural, ha, ha]
    exact z.asIso.hom.isMonoidal.tensor X Y

/-- The Koszul-corrected crossing maps to the ordinary flip. -/
theorem map_corrected [NeZero (2 : k)] (h : IsSuperFiberFunctor F z) (p : Parity C)
    (hp : ∀ X, F.map (p.app X) = z.asIso.hom.hom.app X) (X Y : C) :
    μ F X Y ≫ F.map (Parity.sign k (p.app X) (p.app Y) ≫ (β_ X Y).hom) =
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  let := h.linear
  let := h.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  rw [F.map_comp, ← Category.assoc, Parity.map_sign, hp, hp, Category.assoc, h.braided,
    ← Category.assoc, ← Category.assoc, Parity.sign_square _ _ _ (h.square_app X) (h.square_app Y)]
  exact congrArg (· ≫ μ F Y X) (Category.id_comp (β_ (F.obj X) (F.obj Y)).hom)

end

variable [IsAlgClosed k] [CharZero k] [FusionCategory k C] [SymmetricCategory C]
    {F G : C ⥤ ModuleCat.{w} k} [F.Monoidal] [G.Monoidal]
    {z : TensorAut F} {t : TensorAut G}

/-- Under one lift of parity there exists a tensor isomorphism, even in
every degree, between the two super fiber functors. -/
theorem exists_evenIso_of_lift (hF : IsSuperFiberFunctor F z) (hG : IsSuperFiberFunctor G t)
    (lift : LiftsParity z) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
      z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X := by
  obtain ⟨p, hp⟩ := hF.exists_parity lift
  have hq := hF.same_parity hG p hp
  have hf : CommonFlip F G := fun X Y =>
    ⟨_, hF.map_corrected p hp X Y, hG.map_corrected p hq X Y⟩
  obtain ⟨e, he⟩ := hf.exists_monoidalIso hF.toIsFiberFunctorBase hG.toIsFiberFunctorBase
  refine ⟨e, he, fun X => ?_⟩
  rw [← hp, ← hq]
  exact e.hom.naturality (p.app X)

end IsSuperFiberFunctor
end CatLib.Tannaka
