/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:11:15 +08:00
-/
module

public import CatLib.TwoCategory.Sums
public import CatLib.TwoCategory.Condensation.Induced

/-! # Direct sums of condensations

A retract of parallel arrows between sums can be constructed one matrix
entry at a time. For the identity arrow only diagonal entries matter.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits

/-- A fully faithful functor reflects a chosen retraction `F X ◁ F Y`. -/
def reflectRetract {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.Full] [F.Faithful] {X Y : C} (r : Retract (F.obj X) (F.obj Y)) :
    Retract X Y where
  i := F.preimage r.i
  r := F.preimage r.r
  retract := F.map_injective (by simp)

/-- Retractions in a family of categories assemble pointwise. -/
def piRetract {ι : Type*} {C : ι → Type*} [∀ i, Category* (C i)]
    {X Y : ∀ i, C i} (r : ∀ i, Retract (X i) (Y i)) : Retract X Y where
  i i := (r i).i
  r i := (r i).r
  retract := funext fun i => (r i).retract

variable {B : Type*} [Bicategory B] {ι : Type*} {D E : ι → B} {P Q : B}

namespace DirectSum
variable (p : DirectSum D P) (q : DirectSum E Q)

/-- A retract of the identity is detected just on the diagonal entries
`(ι₀ i ≫ f) ≫ π i`. This also works for an empty sum. -/
def identityRetract (f : Q ⟶ Q)
    (r : ∀ i, Retract (𝟙 (E i)) ((q.ι₀ i ≫ f) ≫ q.π i)) : Retract (𝟙 Q) f := by
  classical
  letI := q.couniversal Q
  refine reflectRetract (restrict q.ι₀ Q) (piRetract fun i => ?_)
  letI := q.universal (E i)
  refine reflectRetract (project q.π (E i)) (piRetract fun j => ?_)
  change Retract ((q.ι₀ i ≫ 𝟙 Q) ≫ q.π j) ((q.ι₀ i ≫ f) ≫ q.π j)
  refine (Retract.ofIso ((ρ_ (q.ι₀ i)) ▷ᵢ q.π j)).trans ?_
  by_cases h : i = j
  · subst j
    exact (Retract.ofIso (q.diagonal i)).trans (r i)
  · let z := q.offDiagonal i j h
    exact ⟨z.to_ _, z.from_ _, z.eq_of_src _ _⟩

variable (c : ∀ i, Condensation (D i) (E i))

/-- The forward map has components `π i ≫ (c i).f`. -/
def sumForward : P ⟶ Q := q.toProductCone.lift (fun i => p.π i ≫ (c i).f)

/-- The return map restricts to `(c i).g ≫ ι₀ i`. -/
def sumReturn : Q ⟶ P := q.toCoproductCocone.desc (fun i => (c i).g ≫ p.ι₀ i)

/-- The diagonal entry of the composite is the original round trip. -/
def diagonalComposite (i : ι) :
    (q.ι₀ i ≫ (p.sumReturn q c ≫ p.sumForward q c)) ≫ q.π i ≅ (c i).g ≫ (c i).f :=
  ((α_ _ _ _).symm ▷ᵢ q.π i) ≪≫ α_ _ _ _ ≪≫
    ((q.toCoproductCocone.ιDesc (fun j => (c j).g ≫ p.ι₀ j) i) ▷ᵢ _) ≪≫
    (_ ◁ᵢ q.toProductCone.liftπ (fun j => p.π j ≫ (c j).f) i) ≪≫
    α_ _ _ _ ≪≫ ((c i).g ◁ᵢ ((α_ _ _ _).symm ≪≫
      (p.diagonal i ▷ᵢ (c i).f) ≪≫ λ_ _))

/-- Taking finite sums preserves condensations, using just the universal
properties and the diagonal identities of the two object sums. -/
def condensation : Condensation P Q where
  f := p.sumForward q c
  g := p.sumReturn q c
  retraction := q.identityRetract _ fun i =>
    (c i).retraction.trans (Retract.ofIso (p.diagonalComposite q c i).symm)

end DirectSum
end CatLib.TwoCategory
