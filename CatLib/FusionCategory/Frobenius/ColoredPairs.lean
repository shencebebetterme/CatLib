/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:31:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SplittingLayouts

/-! # Local splitting in every ordered chart of the colored representation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open Association Disk Sphere ColoredBraid Limits
attribute [local instance] Abelian.hasFiniteBiproducts finite_end

variable {I : Type*} [Fintype I] {F : I → C} {L : Layout F X} {K : Layout F Y}
    {n r i j a b c d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GroupOf r n) V} {f : FreePair} {s : System C κ}
    {g h : GroupOf r n} {t : BraidingTwist C}

open Spectrum

section
variable {k : ℕ}
local notation "N" => a+(b+c+d)+k
variable {z : Fin (a+(b+c+d)+k) → I} (σ' : Representation ℂ (Colored r z) (𝟙_ C ⟶ word F z))
    (act' : ∀ g v, σ' (projection r _ g) v = v ≫ coloredMove F z g)
    (u : GroupOn (a+(b+c+d)+k))
    {μ : Representation ℂ (GroupOf r (a+(b+c+d)+k)) (𝟙_ C ⟶ word F z)}
    (m : Association.discrete μ = σ'.comp (Cuts.chartMap r z u))
    (p : PlaceContinuous κ.toRingHom μ) (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (ss : MixedSplitting C)

include act' m ht p ss s in
theorem at_sizes (hr : 0 < r) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (pair μ ((ordered r (N)).t a (a+b+c))
      ((ordered r (N)).t (a+b) (a+b+c+d))).IsSemisimpleRepresentation := by
  obtain ⟨l,x,j⟩ := Cuts.split_word (m := a+(b+c+d)) (l := k) (z ∘ endpointPerm _ u)
  obtain ⟨y,v,rfl⟩ := Cuts.split_word (m := a) (l := b+c+d) l
  obtain ⟨o,g,rfl⟩ := Cuts.split_word (m := b+c) (l := d) v
  obtain ⟨j₁,j₂,rfl⟩ := Cuts.split_word (m := b) (l := c) o
  let P := flat F y
  let A := flat F j₁
  let B := flat F j₂
  let D := flat F g
  let R := flat F x
  let L := (P.join ((A.join B).join D)).join R
  let : IsIso L.map := by simp only [L,P,A,B,D,R,Layout.join,flat]; infer_instance
  have e : z ∘ endpointPerm _ u = L.colors := j.symm
  have v : Marked μ L (L.arrange u e).toLinearMap := marked_arrange (L := L) u e σ' act' m
  exact in_layout (s := s) p t ht ss A B D hr P R (L.arrange u e) v
    rfl (by change b = _; omega) (by change c = _; omega)
    (by change d = _; omega) (by change k = _; omega)
    (by omega) (by omega) (by omega) (by omega)
end

variable {w : Fin n → I} (σ : Representation ℂ (Colored r w) (𝟙_ C ⟶ word F w))
    (act : ∀ g v, σ (projection r _ g) v = v ≫ coloredMove F w g)
    (x : GroupOn n)
    {τ : Representation ℂ (GroupOf r n) (𝟙_ C ⟶ word F w)}
    (k : Association.discrete τ = σ.comp (Cuts.chartMap r w x))

include act k s in
theorem pairs (p : PlaceContinuous κ.toRingHom τ)
    (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _) (ss : MixedSplitting C)
    (hr : 0 < r) : Association.Pairs τ := by
  intro a b c d ab bc cd dn
  obtain ⟨i,j,l,q,rfl,rfl,rfl,rfl⟩ :
      ∃ i j l q, n = a+(i+j+l)+q ∧ b = a+i ∧ c = a+i+j ∧ d = a+i+j+l :=
    ⟨b-a,c-b,d-c,n-d,by omega⟩
  exact at_sizes (s := s) (a := a) (b := i) (c := j) (d := l) (k := q)
    σ act x k p (t := t) ht ss hr (by omega) (by omega) (by omega)
end Cable


end CatLib.Frobenius.Growth
