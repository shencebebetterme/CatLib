/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:47:38 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.DiagramClass
public import CatLib.CategoryTheory.Homological.Relative.PostExact

/-! # A null product of two allowable extensions

FGS Lemma 2.7 and Corollary 2.8. The witnesses in both criteria are
actual allowable short exact sequences and maps of short exact sequences.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {X Y Z : C} {i : X ⟶ Y} {q : Y ⟶ Z}

namespace AllowableExact
open Bar
variable {L : D ⥤ C} (a : L ⊣ U)
  (h : AllowableExact U i q)

local notation "G" => Adjunction.toComonad a
local notation "ε" => Adjunction.counit a
local notation "P" => Bar.power (Comonad.toFunctor (Adjunction.toComonad a))
local notation "T" => Bar.term (Comonad.toFunctor (Adjunction.toComonad a))
local notation "∂" => Bar.d (Adjunction.counit a)
local notation "R" => Bar.augmented (Adjunction.counit a)

variable [Preadditive D] [U.Additive]

attribute [local instance] powerAdditive
attribute [local instance] additive


variable [U.Faithful] [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
  (k : Type*) [CommRing k] [Linear k C]
  {B V : C} {j : Z ⟶ B} {g : B ⟶ V} (t : AllowableExact U j g)
local notation "res" => resolution a
local notation "Ext" => fun M N n => CatLib.Bar.relativeExt a M k N n

/-- The two-extension obtained by splicing `t` with `h`. -/
def splice : Ext V X 2 :=
  Augmented.yoneda k (res V) (res Z) (t.extensionClass a k) (h.extensionClass a k)

theorem splice_zero_iff_preimage :
    h.splice a k t = 0 ↔ ∃ y : Ext B X 1, precompClass (ε) k X j 1 y = h.extensionClass a k := by
  refine Iff.trans ?_ (t.exact_connect a k X 1 (h.extensionClass a k))
  rw [t.connect_yoneda, pow_one, neg_one_smul,
    neg_eq_zero, EmbeddingLike.map_eq_zero_iff]
  rfl

theorem splice_zero_iff_image :
    h.splice a k t = 0 ↔ ∃ y : Ext V Y 1, (R V).postClass k q 1 y = t.extensionClass a k :=
  h.exact_postConnect a k (res V) 1 _

theorem splice_zero_iff_pullback :
    h.splice a k t = 0 ↔ ∃ (M : C) (i' : X ⟶ M) (q' : M ⟶ B),
      AllowableExact U i' q' ∧ Diagram i q i' q' (𝟙 X) j := by
  rw [splice_zero_iff_preimage]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨M, i', q', s, rfl⟩ := exists_extensionClass a k y
    refine ⟨M, i', q', s, (h.diagram_iff_class a k s _ _).mpr ?_⟩
    rw [Augmented.postClass_id, LinearMap.id_apply]
    exact hy
  · rintro ⟨M, i', q', s, d⟩
    have e := (h.diagram_iff_class a k s _ _).mp d
    rw [Augmented.postClass_id, LinearMap.id_apply] at e
    exact ⟨_, e⟩

omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesEpimorphisms]
  [U.PreservesMonomorphisms] in
theorem precompClass_id (M N : C) (n : ℕ) :
    precompClass (ε) k N (𝟙 M) n = LinearMap.id := by
  ext x
  obtain ⟨f, rfl⟩ := (R M).classOf_surjective k N n x
  rw [LinearMap.id_apply]
  apply precompClass_apply
  rw [CategoryTheory.Functor.map_id, id_comp]

theorem splice_zero_iff_pushout :
    h.splice a k t = 0 ↔ ∃ (M : C) (i' : Y ⟶ M) (q' : M ⟶ V),
      AllowableExact U i' q' ∧ Diagram i' q' j g q (𝟙 V) := by
  rw [splice_zero_iff_image]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨M, i', q', s, rfl⟩ := exists_extensionClass a k y
    refine ⟨M, i', q', s, (s.diagram_iff_class a k t _ _).mpr ?_⟩
    rw [precompClass_id, LinearMap.id_apply]
    exact hy.symm
  · rintro ⟨M, i', q', s, d⟩
    have e := (s.diagram_iff_class a k t _ _).mp d
    rw [precompClass_id, LinearMap.id_apply] at e
    exact ⟨_, e.symm⟩

theorem splice_ne_zero_left [Subsingleton (relativeExt a B k X 1)] (ns : ¬ IsSplitEpi q) :
    h.splice a k t ≠ 0 := by
  rw [Ne, splice_zero_iff_preimage]
  rintro ⟨y, hy⟩
  rw [Subsingleton.elim y 0, map_zero, eq_comm, extensionClass_eq_zero] at hy
  exact ns hy

theorem splice_ne_zero_right [Subsingleton (relativeExt a V k Y 1)] (ns : ¬ IsSplitEpi g) :
    h.splice a k t ≠ 0 := by
  rw [Ne, splice_zero_iff_image]
  rintro ⟨y, hy⟩
  rw [Subsingleton.elim y 0, map_zero, eq_comm, extensionClass_eq_zero] at hy
  exact ns hy

end AllowableExact

end CatLib
