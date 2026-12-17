/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:24:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidTransport
public import CatLib.FusionCategory.Frobenius.LimitGauge

/-! # Simultaneous limits of the recoupling and braiding matrices

One can specify any finite family of braidings, in particular the
braiding and its reverse, to include the entries of the inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Filter FusionMultiplicity FusionMultiplicity.Rules BraidCoordinates
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k ι J σ : Type} [Field k]

def GaugeData.family (d : GaugeData N σ) (J : Type) : GaugeData N (J × σ) where
  act u x p := d.act u (fun i => x (p.1,i)) p.2
  one x := funext fun p => congrFun (d.one (fun i => x (p.1,i))) p.2
  mul u v x := funext fun p => congrFun (d.mul u v (fun i => x (p.1,i))) p.2
  map f u x := funext fun p => congrFun (d.map f u (fun i => x (p.1,i))) p.2

theorem GaugeData.finite_family [Finite J] (d : GaugeData N σ)
    (P : N.Recoupling k) (x : J → σ → k) (h : ∀ j, d.FiniteChoices P (x j)) :
    (d.family J).FiniteChoices P (Function.uncurry x) := by
  let := fun j => (show Finite (d.choices P (x j)) from h j)
  apply (Set.finite_range (fun z : ∀ j, d.choices P (x j) =>
    Function.uncurry (fun j => (z j).val))).subset
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨fun j => ⟨d.act u (x j), u,hu,rfl⟩,rfl⟩

namespace UltraLimit

variable [IsAlgClosed k] [CharZero k] (U : Ultrafilter ι) (w : AbsoluteValue k ℝ≥0)

theorem limit_braid [Finite J] (P : N.RigidForm k) (B : J → BraidedCategory P.Space)
    (g : ι → N.VertexGauge k)
    (hf : ∀ a b c d x y, ∃ C, ∀ᶠ i in U, w ((g i • P.data).F a b c d x y) ≤ C)
    (hg : ∀ a b c d x y, ∃ C, ∀ᶠ i in U, w ((g i • P.data).G a b c d x y) ≤ C)
    (hb : ∀ j p, ∃ C, ∀ᶠ i in U, w ((data N).act (g i) (braid P.data (B j)) p) ≤ C) :
    ∃ u : N.VertexGauge (FieldLimit U w),
      (∀ j p, Specializes U w (fun i => (data N).act (g i) (braid P.data (B j)) p)
        ((data N).act u (incl U w ∘ braid P.data (B j)) p)) ∧
      (∀ a b c d x y, Specializes U w (fun i => (g i • P.data).F a b c d x y)
        ((u • P.data.map (incl U w)).F a b c d x y)) ∧
      (∀ a b c d x y, Specializes U w (fun i => (g i • P.data).G a b c d x y)
        ((u • P.data.map (incl U w)).G a b c d x y)) := by
  obtain ⟨u,hu,he⟩ := limit_joint U w ((data N).family J) P _
    ((data N).finite_family P.data (fun j => braid P.data (B j))
      (fun j => BraidCoordinates.finite P (B j))) g (fun p => hb p.1 p.2) hf hg
  exact ⟨u,fun j p => hu (j,p),he⟩

end UltraLimit
end CatLib.Frobenius
