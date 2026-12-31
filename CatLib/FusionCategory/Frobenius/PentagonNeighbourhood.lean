/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:39:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SplittingByGauges
public import CatLib.FusionCategory.Finiteness.OpenGauge
public import CatLib.AlgebraicGeometry.OpenDescent

/-! # A common vertex gauge near the trivial word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


open FusionMultiplicity FusionMultiplicity.Rules Slots

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {P : N.RigidForm ℂ} {g : N.VertexGauge ℂ}
    {ℓ p n : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {f : FreePair}

open MvPolynomial

variable {ρ : Actions I M}

def coordinates (P : N.RigidForm ℂ) (ρ : Actions I M) (f : FreePair) :
    AssociatorCoordinate I M → ℂ
  | (false,a,b,c,d,x,y) => (ρ a b c d f⁻¹ * forward P.data a b c d) x y
  | (true,a,b,c,d,x,y) => (reverse P.data a b c d * ρ a b c d f) y x

theorem at_one : coordinates P ρ 1 = P.data.coordinates := by
  funext i
  obtain ⟨i,a,b,c,d,x,y⟩ := i
  cases i <;> simp [coordinates,Recoupling.coordinates,forward,reverse]

theorem coordinates_continuous (P : N.RigidForm ℂ) (s : AtPlace κ n ρ)
    (i : AssociatorCoordinate I M) :
    Continuous fun f => κ (coordinates P ρ f i) := by
  let l (x y : Path I M) : Dual ℂ (Mat I M ℂ) :=
    { toFun := fun X => X x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨i,a,b,c,d,x,y⟩ := i
  cases i
  · exact ((s.cont a b c d).comp continuous_inv).map
      (LinearMap.mulRight ℂ (forward P.data a b c d)) (l x y)
  exact (s.cont a b c d).map (LinearMap.mulLeft ℂ (reverse P.data a b c d)) (l y x)

theorem polynomial_continuous (P : N.RigidForm ℂ) (s : AtPlace κ n ρ)
    (t : MvPolynomial (AssociatorCoordinate I M) ℂ) :
    Continuous fun f => κ (eval (coordinates P ρ f) t) := by
  induction t using MvPolynomial.induction_on with
  | C r => simp only [eval_C]; exact continuous_const
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul_X _ i h => simp only [map_mul,eval_X]; exact h.mul (coordinates_continuous P s i)

/-- Existence of a normalized recoupling for each pentagon word, with the
specified two matrix formulas. No rigidity of the new point is required. -/
def RealizesWords (P : N.RigidForm ℂ) (ρ : Actions I M) : Prop :=
  ∀ f, PentagonWord f → ∃ A : N.Recoupling ℂ, A.coordinates = coordinates P ρ f

theorem RealizesWords.nearby (r : RealizesWords P ρ) (s : AtPlace κ n ρ) : Nearby P ρ := by
  obtain ⟨q,hq,b⟩ := Affine.exists_principal_neighborhood (recouplingChart N ℂ).point
    (N.isOpen_fusion_orbit_ambient ℂ P.data ⟨P.rigid⟩) (MulAction.mem_orbit_self P.data)
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective q
  let U := {f | κ (eval (coordinates P ρ f) t) ≠ 0}
  refine ⟨U,isOpen_ne_fun (polynomial_continuous P s t) continuous_const,?_,?_⟩
  · change κ (eval (coordinates P ρ 1) t) ≠ 0
    rw [at_one,map_ne_zero_iff _ κ.injective]
    exact hq
  intro f u w
  obtain ⟨A,h⟩ := r f w
  have v : eval A.coordinates t ≠ 0 := by
    rw [h]
    exact fun e => u (by rw [e,map_zero])
  obtain ⟨g,rfl⟩ := b A v
  refine ⟨g,fun a b c d => Matrix.ext fun x y => ?_,fun a b c d => Matrix.ext fun y x => ?_⟩
  · exact congrFun h (false,a,b,c,d,x,y)
  exact congrFun h (true,a,b,c,d,x,y)

theorem WeightedPentagons.regular (w : WeightedPentagons) (s : AtPlace κ n ρ) (pos : 0 < n)
    (h : Channels P ρ) (r : RealizesWords P ρ) : RegularSplitting ρ :=
  w.split s pos h (r.nearby s)


end CatLib.Frobenius.Growth
