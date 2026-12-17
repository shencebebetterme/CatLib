/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:51:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuedRational
public import CatLib.FusionCategory.Frobenius.ValuedConjugate
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Order.Zorn

/-! # Maximal realizable intermediate fields

The finite diagrams in a chain union all lie in individual stages.
A maximal stage is relatively algebraically closed by valued conjugacy.
Over a nontrivially valued base it also absorbs each transcendental
generator by one-variable specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open Finset IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)

private def good (A : IntermediateField K L) : Prop :=
  ∀ s : Finset L, (↑s : Set L) ⊆ A → ∃ p, Matches (algebraMap K L) V W s p

private theorem good_iff (A : IntermediateField K L) :
    good V W A ↔ Realizable (algebraMap K A) V (W.comap A.val.toRingHom) := by
  constructor
  · intro h s
    obtain ⟨p, hp⟩ := h (s.image A.val) (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact y.property)
    refine ⟨p ∘ A.val, fun x hx => ?_⟩
    have he := hp _ (mem_image_of_mem A.val hx)
    exact ⟨fun c hc => he.1 c (congrArg A.val hc), he.2.1,
      fun _ hy => he.2.2 _ (mem_image_of_mem A.val hy)⟩
  · intro h s hs
    let a : s → A := fun x => ⟨x.val, hs x.property⟩
    obtain ⟨p, hp⟩ := h (s.attach.image a)
    let q := Function.extend A.val p (fun _ => 0)
    have eq (x : A) : q (x : L) = p x := A.val.injective.extend_apply _ _ x
    have hm (x : L) (hx : x ∈ s) : (⟨x, hs hx⟩ : A) ∈ s.attach.image a :=
      mem_image_of_mem a (mem_attach s ⟨x, hx⟩)
    refine ⟨q, fun x hx => ?_⟩
    have he := hp _ (hm x hx)
    rw [show q x = _ from eq ⟨x, hs hx⟩]
    refine ⟨fun c hc => he.1 c (Subtype.ext hc), he.2.1, fun y hy => ?_⟩
    let X : A := ⟨x, hs hx⟩
    let Y : A := ⟨y, hs hy⟩
    change q ↑(X+Y) = p X + q (Y : L) ∧ q ↑(X*Y) = p X * q (Y : L)
    rw [eq, eq, eq]
    exact he.2.2 _ (hm y hy)

private theorem maximal_good (h : ∀ c, algebraMap K L c ∈ W ↔ c ∈ V) :
    ∃ A, Maximal (good V W) A := by
  have hb : good V W ⊥ := by
    let q := Function.invFun (algebraMap K L)
    have he : Function.LeftInverse q (algebraMap K L) :=
      Function.leftInverse_invFun (algebraMap K L).injective
    intro s hs
    refine ⟨q, fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := mem_bot.mp (hs hx)
    rw [he c]
    refine ⟨fun d hd => ((algebraMap K L).injective hd).symm, (h c).symm, fun y hy => ?_⟩
    obtain ⟨d, rfl⟩ := mem_bot.mp (hs hy)
    rw [← map_add, ← map_mul, he, he, he]
    exact ⟨rfl, rfl⟩
  suffices hs : ∀ c ⊆ {A | good V W A}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub, good V W ub ∧ ∀ z ∈ c, z ≤ ub by
    obtain ⟨A, _, ha⟩ := zorn_le_nonempty₀ _ hs _ hb
    exact ⟨A, ha⟩
  intro c hc hd y hy
  refine ⟨sSup c, ?_, fun _ hz => le_sSup hz⟩
  intro s hs
  have he : IsCompactElement (adjoin K (↑s : Set L)) := adjoin_finset_isCompactElement s
  obtain ⟨A, ha, hle⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp he
    c ⟨y,hy⟩ hd.directedOn (adjoin_le_iff.mpr hs)
  exact hc ha s (adjoin_le_iff.mp hle)

theorem realize_closed [IsAlgClosed K] [IsAlgClosed L]
    (h : ∀ c, algebraMap K L c ∈ W ↔ c ∈ V) {u : K} (hu : u ∉ V) :
    Realizable (algebraMap K L) V W := by
  obtain ⟨A, hA⟩ := maximal_good V W h
  have ha := (good_iff V W A).mp hA.1
  have extend (x : L) (he : Realizable (algebraMap K A⟮x⟯) V
      (W.comap A⟮x⟯.val.toRingHom)) : x ∈ A := by
    let B := A⟮x⟯.restrictScalars K
    have hb : good V W B := (good_iff V W B).mpr he
    have hle : A ≤ B := fun y hy => A⟮x⟯.algebraMap_mem (⟨y, hy⟩ : A)
    exact hA.2 hb hle (show x ∈ B from mem_adjoin_simple_self A x)
  have alg (x : L) (hx : IsAlgebraic A x) : x ∈ A := by
    let : FiniteDimensional A A⟮x⟯ := finiteDimensional_adjoin
      (by rintro y (rfl : y = x); exact hx.isIntegral)
    apply extend
    apply Realizable.algebraic (W.comap A⟮x⟯.val.toRingHom) ha (fun _ => Iff.rfl)
    intro _
    let : Fintype (A⟮x⟯ →ₐ[A] Ultra (large A) K) := fintypeOfAlgHomAdjoinIntegral A hx.isIntegral
    infer_instance
  let : IsAlgClosed A := (IsAlgClosed.algebraicClosure_eq_bot_iff A L).mp
    (eq_bot_iff.mpr fun x hx => mem_bot.mpr
      ⟨⟨x, alg x (mem_algebraicClosure_iff.mp hx)⟩, rfl⟩)
  have hall (x : L) : x ∈ A := by
    by_cases hx : IsAlgebraic A x
    · exact alg x hx
    have hn : algebraMap A L (algebraMap K A u) ∉ W := mt (h u).mp hu
    exact extend x (ha.trans (rational W hn hx))
  exact fun s => hA.1 s (fun x _ => hall x)

end CatLib.Frobenius.ValuedDescent
