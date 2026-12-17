/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:07:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MinusculePair
public import CatLib.HopfAlgebra.Quantum.ShortWeights
public import CatLib.Modular.WZW.Realizable

/-! # Adjoint labels in exceptional minuscule pairs

We obtain the adjoint highest vector of E₆ in the tensor product of its
two minuscule modules, and that of E₇ in the square of its minuscule module.
The orbit witnesses are explicit words in simple reflections.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (t : DynkinType) {k : ℕ}

/-- Simple reflections in Dynkin coordinates, applied in list order. -/
def reflectedLabel (v : Fin t.rank → ℤ) (l : List (Fin t.rank)) : Fin t.rank → ℤ :=
  l.foldl (fun w i j => w j - w i * t.cartan i j) v

private theorem reflectedLabel_mem (b : Weight t k) (hb : b.IsMinuscule)
    (x : b.Orbit) (l : List (Fin t.rank)) :
    ∃ y : b.Orbit, (b.minusculeOrbit hb).label y =
      t.reflectedLabel ((b.minusculeOrbit hb).label x) l := by
  induction l generalizing x with
  | nil => exact ⟨x,rfl⟩
  | cons i l ih =>
    obtain ⟨y,hy⟩ := ih ((b.minusculeOrbit hb).reflect i x)
    refine ⟨y,hy.trans ?_⟩
    have e : (b.minusculeOrbit hb).label ((b.minusculeOrbit hb).reflect i x) =
        fun j => (b.minusculeOrbit hb).label x j -
          (b.minusculeOrbit hb).label x i * t.cartan i j :=
      funext ((b.minusculeOrbit hb).coord i x)
    rw [e]
    rfl

/-- Test for a fundamental label in a pair of minuscule modules, using
only a calculation in the integral Cartan matrix. -/
theorem highest_of_reflected_pair (hk : 1 ≤ k) (a b c : Fin t.rank)
    (ha : t.comark a = 1) (ha' : t.dualMark a = 1)
    (hb : t.comark b = 1) (hb' : t.dualMark b = 1) (l : List (Fin t.rank))
    (h : ∀ j, (Pi.single a 1 : Fin t.rank → ℤ) j +
        t.reflectedLabel (Pi.single b 1) l j = (Pi.single c 1 : Fin t.rank → ℤ) j) :
    ∃ (X : WeightModule (t.quantumDatum k)) (v : X.obj.V),
      GradedHighest (Pi.single c 1) X v ∧ (∀ b j, -2 ≤ X.p.degree b j ∧ X.p.degree b j ≤ 2) := by
  let x : Weight t k := ⟨Pi.single a 1, by simpa [level, Pi.single_apply, ha] using hk⟩
  let y : Weight t k := ⟨Pi.single b 1, by simpa [level, Pi.single_apply, hb] using hk⟩
  have hx : x.IsMinuscule := by
    rw [x.minuscule_iff]
    simp [x, Weight.dualLevel, Pi.single_apply, ha']
  have hy : y.IsMinuscule := by
    rw [y.minuscule_iff]
    simp [y, Weight.dualLevel, Pi.single_apply, hb']
  have e : (y.minusculeOrbit hy).label y.orbitTop = Pi.single b 1 := by
    funext j
    rw [y.minusculeOrbit_top]
    simp [y, Pi.single_apply]
  obtain ⟨z,hz⟩ := t.reflectedLabel_mem y hy y.orbitTop l
  rw [e] at hz
  have hd : (t.quantumDatum k).A.det ≠ 0 := by
    change t.cartan.transpose.det ≠ 0
    rw [Matrix.det_transpose]
    exact t.finiteCartan.det_pos.ne'
  let o := x.minusculeOrbit hx
  let p := y.minusculeOrbit hy
  have hs : ∀ j, o.label x.orbitTop j + p.label z j =
      ((Pi.single c 1 : Fin t.rank → ℕ) j : ℤ) := by
    intro j
    dsimp only [o,p]
    rw [x.minusculeOrbit_top, hz]
    simpa [x, Pi.single_apply] using h j
  obtain ⟨d,hd',hdc⟩ := MinusculeOrbit.Pair.coefficients (t.quantumDatum k) o hd x.orbitTop
  refine ⟨_, _, MinusculeOrbit.Pair.highest (t.quantumDatum k) o p _ d hdc
    ⟨(x.orbitTop,z), funext hs⟩ hd', ?_⟩
  rintro ⟨u,v⟩ j
  change -2 ≤ o.label u j + p.label v j ∧ o.label u j + p.label v j ≤ 2
  have := o.bound u j
  have := p.bound v j
  omega

theorem realizable_of_reflected_pair (hk : 1 ≤ k) (a b c : Fin t.rank)
    (ha : t.comark a = 1) (ha' : t.dualMark a = 1)
    (hb : t.comark b = 1) (hb' : t.dualMark b = 1) (l : List (Fin t.rank))
    (h : ∀ j, (Pi.single a 1 : Fin t.rank → ℤ) j +
        t.reflectedLabel (Pi.single b 1) l j = (Pi.single c 1 : Fin t.rank → ℤ) j) :
    Realizable (t.quantumDatum k) (Pi.single c 1) := by
  obtain ⟨X,v,hv,_⟩ := t.highest_of_reflected_pair hk a b c ha ha' hb hb' l h
  exact ⟨X,v,hv⟩

theorem realizable_adjoint_E₆ (hk : 1 ≤ k) :
    Realizable (E₆.quantumDatum k) (Pi.single 1 1) :=
  E₆.realizable_of_reflected_pair hk 0 5 1 (by decide) (by decide) (by decide) (by decide)
    [5,4,3,2,0] (by decide)

theorem adjoint_E₇ (hk : 1 ≤ k) :
    ∃ (X : WeightModule (E₇.quantumDatum k)) (x : X.obj.V),
      GradedHighest (Pi.single 0 1) X x ∧ (∀ b j, -2 ≤ X.p.degree b j ∧ X.p.degree b j ≤ 2) :=
  E₇.highest_of_reflected_pair hk 6 6 0 (by decide) (by decide) (by decide) (by decide)
    [6,5,4,3,1,2,3,4,5,6] (by decide)

theorem realizable_adjoint_E₇ (hk : 1 ≤ k) :
    Realizable (E₇.quantumDatum k) (Pi.single 0 1) := by
  obtain ⟨X,x,hx,_⟩ := adjoint_E₇ hk
  exact ⟨X,x,hx⟩

end CatLib.WZW.DynkinType
