/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:51:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GenericEvaluations
public import CatLib.FusionCategory.Frobenius.PoleProbes

/-! # Sufficient conditions for testing a normalization by geometric lines -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

open MvPolynomial IntermediateField Filter

variable {b : MvPolynomial J k} {f : PartialMap K E} {G : Filter (PartialMap K E)}

variable [Algebra k E] {v : J → E}

variable {F : Type} [Field F] [Algebra F E] {V : ValuationSubring E}
    {t u : E} {m n r : ℕ} {x : J → k} {j : J} {B : MvPolynomial J k}

/-- The properties used to recognize the arithmetic inertia of a specialization. -/
structure Fits (F : Type) [Field F] [Algebra F E] (V : ValuationSubring E) (m : ℕ)
    (x : J → k) (z : J → K) (D : Subring K) (f : PartialMap K E) : Prop where
  full : Full f.dom
  scalar : ∀ a : k, f.val (algebraMap k K a) = algebraMap k E a
  rational : ∀ i, f.val ((z i)^m) ∈ (algebraMap F E).fieldRange
  le : D ≤ f.dom
  regular : ∀ d ∈ D, f.val d ∈ V
  torus : ∀ i, x i ≠ 0 → V.valuation (f.val (z i)) = 1

theorem Test.fits (a : Test F V p m x j n B v u r)
    (line : Line k F V t) (h : Realizes k z v f)
    (c : Parameters (algebraMap k K) z D b) (ne : aeval x b ≠ 0)
    (inv : (aeval z b)⁻¹ ∈ f.dom) : Fits F V m x z D f := by
  obtain ⟨s,d⟩ := h.regular c a.center line.constants ne inv
  refine ⟨h.full,fun l => (h.scalar l).2,fun i => ?_,s,d,fun i nz => ?_⟩
  · rw [f.pow (h.coord i).1,(h.coord i).2]
    exact a.rational i
  rw [(h.coord i).2,← line.constant nz]
  apply V.valuation.map_eq_of_sub_lt
  rw [line.constant nz]
  exact a.center i

theorem Test.probe (a : Test F V p m x j n B v u r)
    (h : Realizes k z v f) (s : Fits F V m x z D f)
    {H : Set K} (defined : ∀ d ∈ H, d ∈ f.dom) (mem : ∀ d ∈ H, f.val d ∈ tame F V (level x m)) :
    Probe p z D j H f V (tame F V (level x m)).toSubring u r := by
  refine ⟨a.parameter,a.cop,s.le,s.regular,fun d w => ⟨defined _ w,mem _ w⟩,
    fun d => a.grid d d.2,?_,fun i e => ?_⟩
  · obtain ⟨c,m,q,w⟩ := a.main
    exact ⟨⟨c,m⟩,q,(h.coord j).2.trans w⟩
  obtain ⟨c,m,w⟩ := a.other i e
  exact ⟨⟨c,m⟩,(h.coord i).2.trans w⟩

def Admissible (F : Type) [Field F] [Algebra F E] (V : ValuationSubring E)
    (m : ℕ) (z : J → K) (D : Subring K) (L : IntermediateField k K) : Prop :=
  ∀ (x : J → k) (G : Filter (PartialMap K E)), Generic G → (∀ᶠ f in G, Fits F V m x z D f) →
    ∀ a ∈ L, ∀ᶠ f in G, f.val a ∈ tame F V (level x m)

variable [IsAlgClosed E] [IsAlgClosed k] [Fact p.Prime] [CharP E p]
    [Finite J] [Algebra.IsAlgebraic (adjoin k (range z)) K]

theorem Admissible.probes (a : Admissible F V m z D L) (line : Line k F V t)
    (c : Parameters (algebraMap k K) z D b) (pos : 0 < m) (cop : p.Coprime m) :
    Probes p z D b L := by
  intro H fin sub j n B x ne zero test
  let P (f : PartialMap K E) := ∃ v u r, Test F V p m x j n B v u r ∧ Realizes k z v f
  have ind : AlgebraicIndependent k z := c.inj
  have ex (U : Finset K) : ∃ f, P f ∧ ∀ y ∈ U, y ∈ f.dom := by
    obtain ⟨d,nd,m⟩ := finite_domain ind U
    obtain ⟨v,u,r,q,nz⟩ := line.test pos cop x j n zero test nd
    obtain ⟨f,h,i⟩ := realize ind nz
    exact ⟨f,⟨_,_,_,q,h⟩,m _ h.full h.base i⟩
  obtain ⟨G,ng,g,tst⟩ := generic_family ex
  have fit : ∀ᶠ f in G, Fits F V m x z D f := by
    filter_upwards [tst,g (aeval z b)⁻¹] with f p inv
    obtain ⟨v,u,r,q,h⟩ := p
    exact q.fits line h c ne inv
  have all : ∀ᶠ f in G, ∀ y ∈ H, f.val y ∈ tame F V (level x m) :=
    fin.eventually_all.mpr (fun y hy => a x G g fit y (sub hy))
  obtain ⟨f,⟨s,h⟩,d,m⟩ := ((fit.and tst).and ((g.many fin).and all)).exists
  obtain ⟨v,u,r,q,w⟩ := h
  refine ⟨E,inferInstance,inferInstance,f,V,_,u,r,q.probe w s d m,fun A => ?_,?_⟩
  · rw [w.eval]
    exact (q.center.evaluate line.constants A).2.mp
  rw [w.eval]
  exact q.contact

end Axis

end CatLib.Frobenius.External.Companion.Specialization
