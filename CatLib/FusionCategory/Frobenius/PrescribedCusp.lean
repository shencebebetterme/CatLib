/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:25:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecialPointAction

/-! # Prescribed Frobenius over a cusp of a finite tame cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


variable {q : ℕ} {α : RingAut N} {s : V →+* V}

variable {L : Type} [Field L] {β : RingAut L} {ι : ResidueField W →+* L}
    {P : ValuationSubring L} {D : Subring N}

namespace Layer
variable [Finite G] [IsAlgClosed k] [Infinite (ResidueField V)]
    (l : Layer V W ρ x) (cof : Cofinal V)
    (c : Coord x t) (pos : 0 < m) (root : y ^ m = t) (hor : Kummer k ρ y)
include l cof c pos root hor

/-- In the special algebraic closure choose a point above the same cusp.
Agreement there and on the root forces the two actions to agree on the
whole finite extension. The case q = 1 compares geometric inertia. -/
theorem prescribed (h : constants k U) (v : U.valuation t < 1) (ι : ResidueField W →+* L) :
    ∃ P : ValuationSubring L, (∀ d, ι (l.gauss.above.embed d) ∈ P) ∧
      (∀ z : W, z.val = y → P.valuation (ι (residue W z)) < 1) ∧
      ∀ (α : RingAut N) (s : V →+* V) (q : ℕ) (β : RingAut L), Acts x α s q →
        (∀ b, U.valuation b < 1 → U.valuation (α b) < 1) →
        (∀ d, β (ι (l.gauss.above.embed d)) = ι (l.gauss.above.embed d) ^ q) →
        (∀ z w : W, z.val = y → α y = w.val → ι (residue W w) = β (ι (residue W z))) →
        (∀ b ∈ P, P.valuation (β b - b ^ q) < 1) → Matches ι α β := by
  let d := l.tests c pos root hor
  have gal : Over ρ (fixedField k (pt t)) := by rw [← c.field]; exact l.gal
  have vy : U.valuation y < 1 := by
    by_contra! e
    rw [← root,map_pow] at v
    exact v.not_ge (one_le_pow₀ e)
  obtain ⟨a⟩ := cusp_exists gal h v vy V
  have st : Stable (ρ.comp (keeps ρ (pt y)).subtype) W.toSubring :=
    fun g => l.stable cof g.val
  obtain ⟨P,m,k⟩ := a.center h d st ι
  let i := ι.comp l.gauss.above.embed
  have z : CenterAt a (int_le d.below) ι i P := ⟨m,k⟩
  refine ⟨P,m,?_,?_⟩
  · intro r e
    let u : integralRing (chart V y t) := ⟨_,base_int (coord_mem V y t)⟩
    have w := k u
    rw [a.zero h u vy,map_zero,map_zero,sub_zero,reduce_eq] at w
    rw [show r = (⟨_,int_le d.below u.2⟩ : W) from Subtype.ext e]
    exact w
  intro α s q β b p j f w
  have move := b.stable l.gal l.gauss (l.stable cof)
  obtain ⟨g,e⟩ := match_away d.gauss d.over st move b j f
  have inj : Injective (fun x : ResidueField V => x ^ q) := by
    intro a b h
    apply i.injective
    apply β.injective
    exact (j a).trans ((map_pow i a q).symm.trans ((congrArg i h).trans
      ((map_pow i b q).trans (j b).symm)))
  have r : ∀ y' ∈ integralRing (chart V y t), α y' ∈ integralRing (chart V y t) := by
    rw [Diagonal.same_integral (chart_sub root V) (chart_int root pos V)]
    exact (b.coord c).integral_move
  have eq := z.remove inj h b p r w d.free e
  rw [eq,map_one,mul_one] at e
  exact e

end Layer

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
