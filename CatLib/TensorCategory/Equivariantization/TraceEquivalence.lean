/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:23:52 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.KaroubianQuotient
public import CatLib.CategoryTheory.SeparableFactor
public import CatLib.TensorCategory.Equivariantization.FreeOrbit
public import CatLib.TensorCategory.Equivariantization.Karoubian
public import CatLib.TensorCategory.Equivariantization.TraceQuotient

/-! # Commuting equivariantization and trace quotients

Projection preserves the orbit coproduct, hence every equivariant object
of the quotient is a retract of a projected free object by averaging.
Full faithfulness and lifting idempotents finish the proof. This avoids
any hypothesis on the number of simple classes or on the characteristic
other than invertibility of the group order.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory Limits CategoricalGroupAction EquivariantObject OrbitCoproduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] ActionStable.quotientAction
variable {k C V : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)
    (G : Type*) [Group G] [Fintype G] [CategoricalGroupAction G C]
    [ActionStable (Discrete G) t.relation]
local notation "E" => projectFunctor G t.relation

/-- The translates of the projected generator still exhibit a coproduct. -/
def projectedFreeCofan (X : C) :
    IsColimit (orbitCofan (V := (E).obj (free G X)) (t.project.map (unit G X))) := by
  let c := Cofan.mk (∐ family G X) (Sigma.ι (family G X))
  have eq : orbitCofan (V := (E).obj (free G X)) (t.project.map (unit G X)) =
      Cofan.mk (f := fun g : G => (act t.Quot g).obj (t.project.obj X))
        (t.project.obj c.pt) (fun g => t.project.map (c.inj g)) := by
    unfold orbitCofan
    apply congrArg (Cofan.mk _)
    funext g
    exact congrArg t.project.map (unit_shift X g)
  rw [eq]
  have hc : IsColimit c := coproductIsCoproduct _
  exact (Cofan.isColimitMapCoconeEquiv t.project _ c) (isColimitOfPreserves t.project hc)

variable [NeZero (Fintype.card G : k)]

/-- A free presentation downstairs with an equivariant section obtained
by averaging the underlying section. -/
theorem project_retract (Y : EquivariantObject G t.Quot) :
    Nonempty (Retract Y ((E).obj (free G Y.obj.as))) := by
  let X := Y.obj.as
  let V' := (E).obj (free G X)
  let i : Y.obj ⟶ V'.obj := t.project.map (unit G X)
  obtain ⟨f,hf⟩ := (orbitFree (V := V') i (t.projectedFreeCofan G X) Y).surjective (𝟙 _)
  let s := forgetSeparation G t.Quot (fun _ _ => division k _ _)
  refine ⟨⟨s.lift (X := Y) (Y := V') i, f, ?_⟩⟩
  rw [← s.post]
  change s.lift (X := Y) (Y := Y) (i ≫ f.hom) = _
  change i ≫ f.hom = 𝟙 _ at hf
  rw [hf]
  exact s.retract (𝟙 Y)

variable {G t} [∀ g : G, (act C g).Linear k] (h : t.Invariant G)

variable {W : Type*} [AddCommGroup W] [Module k W]
    (s : CyclicTrace k (EquivariantObject G C) W)
    (he : ∀ (X : EquivariantObject G C) (f : X ⟶ X), s.tr X f = 0 ↔ t.tr X.obj f.hom = 0)

theorem Invariant.comparison_retracts (Y : EquivariantObject G t.Quot) :
    ∃ X, Nonempty (Retract Y ((h.comparison s he).obj X)) :=
  ⟨s.project.obj (free G Y.obj.as), t.project_retract G Y⟩

variable [IsIdempotentComplete C] [fin : ∀ X : C, FiniteDimensional k (X ⟶ X)]

/-- The linear equivalence of Proposition 3.15 and Remark 3.17 holds
for any invariant cyclic trace. It needs only finite-dimensional endomorphisms. -/
theorem Invariant.comparison_equivalence : (h.comparison s he).IsEquivalence := by
  let := EquivariantObject.idempotentComplete G C
  let (X : EquivariantObject G C) : FiniteDimensional k (X ⟶ X) :=
    FiniteDimensional.of_injective ((forget G C).mapLinearMap k) (forget G C).map_injective
  let := s.quotient_idempotentComplete
  exact equivalenceOfRetracts (h.comparison s he) (.ofFullyFaithful _) (h.comparison_retracts s he)

end CatLib.CyclicTrace
