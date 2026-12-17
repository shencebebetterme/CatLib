/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:13:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskCommute

/-! # Constructing a four-point attachment from the two group elements -/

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
    {l j k : ℕ} (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (o : Order w (τ ∘ joined a b d e))
    {G : Type} [Group G] (π : stabilizer w →* G)
    (σ : Representation ℂ G (𝟙_ D ⟶ word F w))
    (action : ∀ g v, σ (π g) v = v ≫ coloredMove F w g)
    {r : ℕ} (f : Ordered r 4 →* G)
local notation "Q" => modelColors F E τ
local notation "z₀" => coordinates F E τ a b d e o
local notation "u₀" => joined a b d e

/-- The endpoint loops are the two pair twists in disk coordinates.
This condition only involves groups and words. -/
def Endpoints : Prop :=
  ∃ x y : stabilizer u₀, x.val = loopZero m l j k ∧ y.val = loopOne m l j k ∧
    f (Four.zero r) = π (sendBraid τ a b d e o x) ∧
    f (Four.one r) = π (sendBraid τ a b d e o y)

omit [Fintype I] [Fintype K] in
theorem Endpoints.disjoint (h : Endpoints τ a b d e o π f) :
    Disjoint τ a b d e o π f := by
  obtain ⟨x,y,hx,hy,h₀,h₁⟩ := h
  intro g hg
  have cx : Commute g x := by
    apply Subtype.ext
    change g.val * x.val = x.val * g.val
    rw [hx]
    exact (zero_inside hg).symm.eq
  have cy : Commute g y := by
    apply Subtype.ext
    change g.val * y.val = y.val * g.val
    rw [hy]
    exact (one_inside hg).symm.eq
  rw [h₀,h₁]
  exact ⟨(cx.map _).map _,(cy.map _).map _⟩

variable (t : BraidingTwist C)
    (ht : t.θ.hom.app (⨁ modelColors F E τ) = 𝟙 _)
    (h : Endpoints τ a b d e o π f)

include action h ht in
theorem endpoint_zero (v : 𝟙_ D ⟶ word F w) :
    z₀ (σ (f (Four.zero r)) v) =
    z₀ v ≫ middle t (word Q a) (word Q b) (word Q d) (word Q e) := by
  obtain ⟨x,_,hx,_,h₀,_⟩ := h
  rw [h₀,action]
  apply coordinates_action
  rw [coloredMove_eq_block,hx]
  exact (zero_action Q t ht a b d e).2

include action h ht in
theorem endpoint_one (v : 𝟙_ D ⟶ word F w) :
    z₀ (σ (f (Four.one r)) v) =
    z₀ v ≫ first t (word Q a) (word Q b) (word Q d) (word Q e) := by
  obtain ⟨_,y,_,hy,_,h₁⟩ := h
  rw [h₁,action]
  apply coordinates_action
  rw [coloredMove_eq_block,hy]
  exact (one_action Q t ht a b d e).2

def attachment (hc : content w ∘ τ = content a + content b + content d + content e) :
    Attachment Q t (content w ∘ τ) σ f where
  n := m
  m := l
  l := j
  j := k
  a := a
  b := b
  d := d
  e := e
  degree := hc
  z := z₀
  internal := internal_of_disjoint F E τ a b d e o π σ action f
    (Endpoints.disjoint _ _ _ _ _ _ _ _ h)
  left := by
    intro v
    rw [endpoint_zero F E τ a b d e o π σ action f t ht h]
  right := by
    intro v
    rw [endpoint_one F E τ a b d e o π σ action f t ht h]

end CatLib.Frobenius.Disk
