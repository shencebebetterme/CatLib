/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:32:11 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PentagonCoordinates

/-! # Regroup the six fivefold paths by output tree -/

@[expose] public section
namespace CatLib.FusionMultiplicity.PentagonCoordinates

variable {I M E : Type} [Fintype I] [Fintype M] [AddCommMonoid E]

private theorem sum_pairs {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → E) :
    (∑ x, ∑ y, f x y) = ∑ z : X × Y, f z.1 z.2 := by
  rw [Fintype.sum_prod_type]

set_option maxHeartbeats 1800000 in
/-- Compare fivefold paths in any additive monoid by fixing a common output
`(s,m,t,n,u,o,p)`. No independence of the output vectors is needed. -/
theorem by_output
    (f₀ : Path I M → I → M → M → I → M → E)
    (f₁ : Path I M → I → M → M → I → M → Path I M → E)
    (f₂ : Path I M → Path I M → Path I M → I → M → M → I → M → E)
    (f₃ : I → M → M → I → M → Path I M → Path I M → Path I M → E)
    (f₄ : I → M → M → I → M → Path I M → E)
    (f₅ : Path I M → I → M → M → I → M → Path I M → E)
    (h : ∀ (s : I) (m : M) (t : I) (n : M) (u : I) (o p : M),
      (∑ g : M, f₀ (s,m,g) t n o u p) +
      (∑ v : I, ∑ α : M, ∑ β : M, ∑ γ : M, f₁ (v,α,β) s m γ u p (t,n,o)) +
      (∑ v : I, ∑ α : M, ∑ β : M, ∑ w : I, ∑ δ : M, ∑ ε : M, ∑ g : M, f₂ (v,α,β) (w,δ,ε) (u,g,p) s m n t o) =
      (∑ w : I, ∑ δ : M, ∑ ε : M, ∑ v : I, ∑ α : M, ∑ β : M, ∑ g : M, f₃ w δ α v β (u,g,p) (t,ε,o) (s,m,n)) +
      (∑ g : M, f₄ s m n t g (u,o,p)) +
      (∑ w : I, ∑ δ : M, ∑ ε : M, ∑ γ : M, f₅ (w,δ,ε) t γ o u p (s,m,n))) :
      (∑ q₀, ∑ t, ∑ n, ∑ o, ∑ u, ∑ p, f₀ q₀ t n o u p) +
      (∑ q₀, ∑ s, ∑ m, ∑ γ, ∑ u, ∑ p, ∑ q₆, f₁ q₀ s m γ u p q₆) +
      (∑ q₀, ∑ q₁, ∑ q₂, ∑ s, ∑ m, ∑ n, ∑ t, ∑ o, f₂ q₀ q₁ q₂ s m n t o) =
      (∑ w, ∑ δ, ∑ α, ∑ v, ∑ β, ∑ q₅, ∑ q₆, ∑ q₇, f₃ w δ α v β q₅ q₆ q₇) +
      (∑ s, ∑ m, ∑ n, ∑ t, ∑ g, ∑ q₅, f₄ s m n t g q₅) +
      (∑ q₀, ∑ t, ∑ γ, ∑ o, ∑ u, ∑ p, ∑ q₆, f₅ q₀ t γ o u p q₆) := by
  have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset (I × M × I × M × I × M × M))) rfl
    fun v _ => h v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2
  simp only [Finset.sum_add_distrib] at eq
  simp only [sum_pairs] at eq ⊢
  refine Eq.trans ?_ (eq.trans ?_)
  all_goals refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Fintype.sum_equiv
      ⟨fun ⟨⟨s,m,g⟩,t,n,o,u,p⟩ => ((s,m,t,n,u,o,p),g),
       fun ⟨⟨s,m,t,n,u,o,p⟩,g⟩ => ((s,m,g),t,n,o,u,p),
       fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨⟨s,m,g⟩,t,n,o,u,p⟩
    rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨⟨v,α,β⟩,s,m,γ,u,p,⟨t,n,o⟩⟩ => ((s,m,t,n,u,o,p),v,α,β,γ),
       fun ⟨⟨s,m,t,n,u,o,p⟩,v,α,β,γ⟩ => ((v,α,β),s,m,γ,u,p,(t,n,o)),
       fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨⟨v,α,β⟩,s,m,γ,u,p,⟨t,n,o⟩⟩
    rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨⟨v,α,β⟩,⟨w,δ,ε⟩,⟨u,g,p⟩,s,m,n,t,o⟩ => ((s,m,t,n,u,o,p),v,α,β,w,δ,ε,g),
       fun ⟨⟨s,m,t,n,u,o,p⟩,v,α,β,w,δ,ε,g⟩ => ((v,α,β),(w,δ,ε),(u,g,p),s,m,n,t,o),
       fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨⟨v,α,β⟩,⟨w,δ,ε⟩,⟨u,g,p⟩,s,m,n,t,o⟩
    rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨⟨s,m,t,n,u,o,p⟩,w,δ,ε,v,α,β,g⟩ => (w,δ,α,v,β,(u,g,p),(t,ε,o),(s,m,n)),
       fun ⟨w,δ,α,v,β,⟨u,g,p⟩,⟨t,ε,o⟩,⟨s,m,n⟩⟩ => ((s,m,t,n,u,o,p),w,δ,ε,v,α,β,g),
       fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨⟨s,m,t,n,u,o,p⟩,w,δ,ε,v,α,β,g⟩
    rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨⟨s,m,t,n,u,o,p⟩,g⟩ => (s,m,n,t,g,(u,o,p)),
       fun ⟨s,m,n,t,g,⟨u,o,p⟩⟩ => ((s,m,t,n,u,o,p),g),
       fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨⟨s,m,t,n,u,o,p⟩,g⟩
    rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨⟨s,m,t,n,u,o,p⟩,w,δ,ε,γ⟩ => ((w,δ,ε),t,γ,o,u,p,(s,m,n)),
       fun ⟨⟨w,δ,ε⟩,t,γ,o,u,p,⟨s,m,n⟩⟩ => ((s,m,t,n,u,o,p),w,δ,ε,γ),
       fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨⟨s,m,t,n,u,o,p⟩,w,δ,ε,γ⟩
    rfl

end CatLib.FusionMultiplicity.PentagonCoordinates
