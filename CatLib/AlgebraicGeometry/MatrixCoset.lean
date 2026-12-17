/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:14:13 +08:00
-/
module

public import CatLib.AlgebraicGeometry.CommonDensePoint
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Rigidity of nested constructible matrix cosets

Two nested cosets with the same vanishing ideal coincide if the
smaller one is the image on points of an affine scheme of finite
type. Only the smaller coset needs a parametrization. We intersect
its image with a translate, using Chevalley's theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine.MatrixCoset

open Matrix MvPolynomial
set_option backward.isDefEq.respectTransparency false

variable {k n : Type*} [Field k] [Fintype n] [DecidableEq n]

/-- The polynomial coordinates at a particular invertible matrix. -/
def atMatrix (g : GL n k) : MvPolynomial (n × n) k →ₐ[k] k :=
  aeval (fun ij => g ij.1 ij.2)

/-- The vanishing ideal in the ambient affine space of matrices. -/
def vanishing (s : Set (GL n k)) : Ideal (MvPolynomial (n × n) k) :=
  ⨅ g ∈ s, RingHom.ker (atMatrix g)

theorem mem_vanishing (s : Set (GL n k)) (p : MvPolynomial (n × n) k) :
    p ∈ vanishing s ↔ ∀ g ∈ s, atMatrix g p = 0 := by
  simp only [vanishing,Ideal.mem_iInf,RingHom.mem_ker]

theorem vanishing_anti : Antitone (vanishing (n := n) (k := k)) :=
  fun _ _ h _ hp => (mem_vanishing _ _).mpr fun g hg =>
    (mem_vanishing _ _).mp hp g (h hg)

/-- Precompose polynomials with left translation. -/
def translate (a : GL n k) : MvPolynomial (n × n) k →ₐ[k] MvPolynomial (n × n) k :=
  aeval (fun ij => ∑ l, C (a ij.1 l) * X (l,ij.2))

theorem at_translate (a g : GL n k) :
    (atMatrix g).comp (translate a) = atMatrix (a * g) := by
  ext ⟨i,j⟩
  simp [atMatrix,translate, Matrix.mul_apply]

variable {B : Type*} [CommRing B] [Algebra k B]

/-- A polynomial parametrization of a set of matrices by affine points. -/
structure Parametrization (s : Set (GL n k)) (B : Type*) [CommRing B] [Algebra k B] where
  entry : n → n → B
  image : ∀ φ : B →ₐ[k] k, ∃ g ∈ s, ∀ i j, φ (entry i j) = g i j
  surj : ∀ g ∈ s, ∃ φ : B →ₐ[k] k, ∀ i j, φ (entry i j) = g i j

namespace Parametrization
variable {s : Set (GL n k)} (P : Parametrization s B)

def coord : MvPolynomial (n × n) k →ₐ[k] B := aeval (fun ij => P.entry ij.1 ij.2)

theorem eval_eq {g : GL n k} {φ : B →ₐ[k] k} (h : ∀ i j, φ (P.entry i j) = g i j) :
    φ.comp P.coord = atMatrix g := by
  ext ⟨i,j⟩
  simp [coord,atMatrix,h]

variable [IsAlgClosed k] [Algebra.FiniteType k B]

theorem nil_iff (p : MvPolynomial (n × n) k) :
    IsNilpotent (P.coord p) ↔ p ∈ vanishing s := by
  rw [mem_vanishing]
  constructor
  · intro hp g hg
    obtain ⟨φ,hφ⟩ := P.surj g hg
    rw [← P.eval_eq hφ]
    exact (hp.map φ).eq_zero
  · intro h
    by_contra hn
    have ne : ((PrimeSpectrum.basicOpen (P.coord p) : Set (PrimeSpectrum B))).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      exact fun e => hn ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp (SetLike.coe_injective e))
    obtain ⟨φ,hφ⟩ := exists_point_of_nonempty_open k _ (PrimeSpectrum.basicOpen _).isOpen ne
    change φ (P.coord p) ≠ 0 at hφ
    obtain ⟨g,hg,e⟩ := P.image φ
    exact hφ ((DFunLike.congr_fun (P.eval_eq e) p).trans (h g hg))

variable {t : Set (GL n k)}

/-- Lift a point from a larger coset to a smaller constructible coset
with the same vanishing ideal. -/
theorem eq_of_vanishing [Nontrivial B] (sub : s ⊆ t)
    (same : vanishing s = vanishing t)
    (hs : ∀ g ∈ s, ∀ h ∈ s, ∀ l ∈ s, g * h⁻¹ * l ∈ s)
    (ht : ∀ g ∈ t, ∀ h ∈ t, ∀ l ∈ t, g * h⁻¹ * l ∈ t)
    (P : Parametrization s B) : s = t := by
  refine Set.Subset.antisymm sub ?_
  intro u hu
  obtain ⟨φ⟩ := exists_point k B
  obtain ⟨v,hv,_⟩ := P.image φ
  let a := u * v⁻¹
  have h (p : MvPolynomial (n × n) k) :
      IsNilpotent (P.coord p) ↔ IsNilpotent ((P.coord.comp (translate a)) p) := by
    rw [AlgHom.comp_apply,P.nil_iff,P.nil_iff,same,mem_vanishing,mem_vanishing]
    constructor
    · intro hp g hg
      rw [← AlgHom.comp_apply,at_translate]
      exact hp _ (ht u hu v (sub hv) g hg)
    · intro hp g hg
      have e := hp (a⁻¹ * g) (by simpa [a] using ht v (sub hv) u hu g hg)
      rw [← AlgHom.comp_apply,at_translate,mul_inv_cancel_left] at e
      exact e
  obtain ⟨x,y,e⟩ := common_point_of_same_nilpotents _ _ h
  obtain ⟨g,hg,eg⟩ := P.image x
  obtain ⟨l,hl,el⟩ := P.image y
  have eq : g = a * l := by
    have ee : atMatrix g = atMatrix (a * l) := by
      rw [← P.eval_eq eg,← at_translate,← P.eval_eq el]
      exact e
    apply Units.ext
    ext i j
    simpa [atMatrix] using DFunLike.congr_fun ee (X (i,j))
  have hmem := hs g hg l hl v hv
  rwa [eq,mul_inv_cancel_right,show a = u * v⁻¹ from rfl,inv_mul_cancel_right] at hmem

end Parametrization

end CatLib.Affine.MatrixCoset
