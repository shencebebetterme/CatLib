/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:21:58 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TraceScaling
public import CatLib.TensorCategory.Equivariantization.Abelian
public import CatLib.TensorCategory.Equivariantization.Quotient
public import CatLib.TensorCategory.Equivariantization.Separable

/-! # Negligibility after forgetting equivariance

Etingof–Ostrik, Proposition 3.15. Averaging a return map leaves its
trace pairing with every intertwiner unchanged. Thus an equivariant
morphism is negligible exactly when its underlying map is negligible.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory Limits CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency false

/-- Unique division by an integer nonzero in the field of scalars. -/
theorem division (k : Type*) [Field k] (n : ℕ) [NeZero (n : k)]
    (V : Type*) [AddCommGroup V] [Module k V] : Function.Bijective (fun v : V => n • v) := by
  have e : Function.LeftInverse (fun v : V => (n : k)⁻¹ • v) (fun v : V => n • v) := by
    intro v
    dsimp only
    rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ (NeZero.ne _)]
  refine ⟨e.injective, fun v => ⟨(n : k)⁻¹ • v, ?_⟩⟩
  dsimp only
  rw [← Nat.cast_smul_eq_nsmul k, smul_inv_smul₀ (NeZero.ne _)]

variable {k C V : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C]
    [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)
    (G : Type*) [Group G] [CategoricalGroupAction G C]

/-- Each action functor preserves the trace of all endomorphisms. -/
def Invariant : Prop :=
  ∀ (g : G) (X : C) (f : X ⟶ X), t.tr ((act C g).obj X) ((act C g).map f) = t.tr X f

variable {t G} (h : t.Invariant G)
include h

/-- Invariance suffices to descend the entire coherent group action. -/
theorem Invariant.stable : ActionStable (Discrete G) t.relation where
  map := by
    rintro ⟨g⟩ X Y f i hi a
    change t.tr _ ((act C g).map f ≫ a) = t.tr _ ((act C g).map i ≫ a)
    obtain ⟨b,rfl⟩ := (act C g).map_surjective (X := Y) (Y := X) a
    rw [← Functor.map_comp, ← Functor.map_comp, h g, h g, hi b]

/-- Conjugating by the equivariance isomorphism does not affect the trace. -/
theorem Invariant.translate (g : G) (X : EquivariantObject G C) (f : X.obj ⟶ X.obj) :
    t.tr _ (EquivariantObject.translate g X X f) = t.tr _ f := by
  rw [EquivariantObject.translate, t.cyclic, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, h g]

variable [HasBinaryProducts C] [Fintype G] [NeZero (Fintype.card G : k)]

/-- The average has the same trace pairing with each intertwiner. -/
theorem Invariant.average_pairing {X Y : EquivariantObject G C} (f : X ⟶ Y)
    (a : Y.obj ⟶ X.obj) :
    t.tr _ (f.hom ≫ (average G C (fun _ _ => division k _ _) Y X a).hom) =
    t.tr _ (f.hom ≫ a) := by
  apply (division k (Fintype.card G) V).injective
  change Fintype.card G • t.tr _ _ = Fintype.card G • t.tr _ _
  rw [← map_nsmul, ← Preadditive.comp_nsmul, average_order, Preadditive.comp_sum, map_sum]
  have e (g : G) : t.tr _ (f.hom ≫ EquivariantObject.translate g Y X a) = t.tr _ (f.hom ≫ a) := by
    have b := h.translate g X (f.hom ≫ a)
    rwa [translate_comp g X Y X, translate_hom] at b
  simp only [e, Finset.sum_const, Finset.card_univ]

variable [∀ g : G, (act C g).Linear k]

/-- Proposition 3.15, the equality of radicals used to construct the comparison. -/
theorem Invariant.mem_radical_iff {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    f ∈ (t.comap (forget G C)).radical X Y ↔ f.hom ∈ t.radical X.obj Y.obj := by
  constructor
  · intro hf g
    rw [← h.average_pairing f g]
    exact hf _
  exact fun hf g => hf g.hom

end CatLib.CyclicTrace
