/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:13:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedIntervals

/-! # The five-cut relation from a single potential -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology ArtinBraid ColoredBraid Disk
variable {n a b c d i j r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {I : Type} {J : Type*} {w : Fin n → J}

variable {σ : Representation ℂ (Colored r w) V}
    {S : Hodge.FourForms (Module.Dual ℂ V) r}
    {x : GroupOn n} {q : cocycles₁ (Rep.of σ.dual)}
    {v : GroupOf r n → Module.Dual ℂ V}

variable [Fintype I] [Fintype J] {e : I ≃ J} {ss : SliceSemisimple e σ}
    {N : Normalizations e σ}

/-- The only periods used by the disk proof. The long and short routes
have the same endpoints, in the same section and the same coordinates. -/
theorem five_cuts (h : Hodge.Adapted e σ (S.sections σ.dual) ss N)
    (t : ∀ x, Compatible S f (σ.dual.comp (Cuts.chartMap r w x))) : FiveCuts e σ N q := by
  intro x i j k l hi ij jk kl ln
  dsimp only
  intro y t₀ t₁ t₂ t₃ t₄ h₀ h₁ h₂ h₃ h₄
  obtain ⟨V',p⟩ := (t x).lifts (restrict q (Cuts.chartMap r w x))
  obtain ⟨u,v,w',z,s,c⟩ := (t x).coherent.walk (a := n-l) (b := n-k) (c := n-j) (d := n-i)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have m := c.reach.next c.first
  have v₀ := (p.marked (q := q) c.reach c.fourth).reverse
  have v₁ := (p.marked (q := q) m c.second).reverse
  have v₂ := (p.marked (q := q) (c.reach.next c.fourth) c.fifth).reverse
  have v₃ := (p.marked (q := q) c.reach c.first).reverse
  have v₄ := p.marked (q := q) (m.next c.second) c.third
  simp only [Nat.sub_zero,show n-(n-i)=i by omega,show n-(n-j)=j by omega,
    show n-(n-k)=k by omega,show n-(n-l)=l by omega] at v₀ v₁ v₂ v₃ v₄
  rw [v₀.period h h₀,v₁.period h h₁,v₂.period h h₂,v₃.period h h₃,v₄.period h h₄]
  simp only [LinearMap.neg_apply,LinearMap.sub_apply]
  abel

theorem five_periods [FiniteDimensional ℂ V] (e : I ≃ J) (hr : 0 < r)
    (t : ∀ x, Compatible S f (σ.dual.comp (Cuts.chartMap r w x))) : FivePeriods e σ := by
  obtain ⟨N,h⟩ := Hodge.adapt e σ (S.sections σ.dual) (slices e t) hr
  exact fun _ => ⟨N,h.reversible hr,five_cuts h t⟩

end Association

end CatLib.Frobenius.Growth
