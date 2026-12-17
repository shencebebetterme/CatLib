/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:36:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskConjugate

/-! # One explicit four-point map per ordered partition of the content -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {I : Type u} {K : Type} {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {C : Type} [SmallCategory C] [FusionCategory ℂ C]
    (F : I → D) (E : D ≌ C) [BraidedCategory D] [BraidedCategory C] [E.functor.Braided] [E.functor.Linear ℂ]
    (τ : K ≃ I) {n m : ℕ}


open Sphere
variable [Fintype I] [Fintype K] {w : Fin n → I}

open Boundary groupCohomology
variable (r : ℕ)

def standard (a b d e : Index K) (h : Active (content w ∘ τ) a b d e) :
    Ordered r 4 →* Colored r w :=
  slice r τ (letters a) (letters b) (letters d) (letters e)
    (Classical.choice (active_order τ a b d e h))

omit [Fintype I] [Fintype K] in
theorem Order.same_content {v : Fin m → I} (o : Order w v) : content w = content v := by
  cases o with
  | braid v x h => exact (content_eq_iff w v).mpr ⟨x,h⟩

variable {l j k : ℕ} (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (o : Order w (τ ∘ joined a b d e))

omit [Fintype I] in
theorem order_active (o : Order w (τ ∘ joined a b d e))
    (ha : 0 < m) (hb : 0 < l) (hd : 0 < j) (he : 0 < k) :
    Active (content w ∘ τ) (idx a) (idx b) (idx d) (idx e) := by
  refine ⟨ha,hb,hd,he,?_⟩
  change content w ∘ τ = content a + content b + content d + content e
  rw [o.same_content,← relabel_content,← Function.comp_assoc,τ.symm_comp_self,
    Function.id_comp,joined,content_concat,content_concat,content_concat]

theorem standard_conjugate (o : Order w (τ ∘ joined a b d e))
    (h : Active (content w ∘ τ) (idx a) (idx b) (idx d) (idx e)) :
    ∃ g : Colored r w, ∀ x, g * standard τ r (idx a) (idx b) (idx d) (idx e) h x =
      slice r τ a b d e o x * g :=
  slice_conjugate r τ (content_letters (idx a)) (content_letters (idx b))
    (content_letters (idx d)) (content_letters (idx e)) _ o

/-- All choices of nonempty lists and all choices of paths. -/
def AllSlices {A : Rep.{0} ℂ (Colored r w)} (c : cocycles₁ A) : Prop :=
  ∀ {m l j k : ℕ} (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K),
    0 < m → 0 < l → 0 < j → 0 < k →
      ∀ o : Order w (τ ∘ joined a b d e), TrivialAlong c (slice r τ a b d e o)

theorem allSlices_iff {A : Rep.{0} ℂ (Colored r w)} (c : cocycles₁ A) :
    AllSlices τ r c ↔ ∀ a b d e h, TrivialAlong c (standard τ r (w := w) a b d e h) := by
  constructor
  · intro h a b d e he
    exact h _ _ _ _ he.1 he.2.1 he.2.2.1 he.2.2.2.1 _
  · intro h m l j k a b d e ha hb hd he o
    have H := order_active τ a b d e o ha hb hd he
    obtain ⟨g,hg⟩ := standard_conjugate τ r a b d e o H
    exact change_order (h _ _ _ _ H) g hg

local notation "π" => projection r (stabilizer w)
local notation "Q" => modelColors F E τ

def standardDisks (σ : Representation ℂ (Colored r w) (𝟙_ D ⟶ word F w))
    (action : ∀ g v, σ (π g) v = v ≫ coloredMove F w g)
    (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ Q) = 𝟙 _)
    (a b d e : Index K) (h : Active (content w ∘ τ) a b d e) :
    Entry Q t (content w ∘ τ) σ (standard τ r a b d e h) a b d e := by
  let o := Classical.choice (active_order τ a b d e h)
  have x : Entry Q t (content w ∘ τ) σ (standard τ r a b d e h)
      (idx (letters a)) (idx (letters b)) (idx (letters d)) (idx (letters e)) :=
    Entry.ofAttachment (attachment F E τ (letters a) (letters b) (letters d)
      (letters e) o π σ action _ t ht (slice_endpoints r τ _ _ _ _ o)
      (active_content τ a b d e h))
  rw [idx_letters,idx_letters,idx_letters,idx_letters] at x
  exact x

end CatLib.Frobenius.Disk
