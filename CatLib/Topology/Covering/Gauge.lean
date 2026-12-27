/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1166.
-/
module

public import CatLib.Topology.Covering.Transport
public import Mathlib.Tactic.Group

@[expose] public section

/-! # Gauge transformations of fundamental groupoid functors -/

open CategoryTheory MulOpposite

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

theorem ext' {τ τ' : PathTransport X G}
    (h : ∀ {x y : X} (γ : Path x y), τ.along γ = τ'.along γ) : τ = τ' := by
  apply Functor.hext (fun _ => Subsingleton.elim _ _)
  rintro ⟨x⟩ ⟨y⟩ γ
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  exact heq_of_eq (congrArg op (h δ))

variable (τ : PathTransport X G)

theorem along_congr {a b a' b' : X} (p : Path a b) (q : Path a' b')
    (h : ∀ t, p t = q t) : τ.along p = τ.along q := by
  have ha : a = a' := by simpa using h 0
  have hb : b = b' := by simpa using h 1
  subst a' b'
  exact congrArg τ.along (Path.ext (funext h))

theorem along_symm {a b : X} (γ : Path a b) :
    τ.along γ.symm = (τ.along γ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← τ.along_trans]
  exact (τ.along_homotopic ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩).trans (τ.along_refl _)

/-- Conjugate each path by the chosen group elements at its two endpoints. -/
noncomputable def gauge (τ : PathTransport X G) (h : X → G) : PathTransport X G where
  obj _ := SingleObj.star _
  map {x y} γ := op ((h x.as)⁻¹ * MulOpposite.unop (τ.map γ) * h y.as)
  map_id x := by
    rw [τ.map_id, SingleObj.id_as_one, unop_one, mul_one, inv_mul_cancel, op_one,
      SingleObj.id_as_one]
  map_comp {x y z} γ γ' := by
    rw [τ.map_comp, SingleObj.comp_as_mul, SingleObj.comp_as_mul,
      unop_mul, ← op_mul]
    apply congrArg op
    group

theorem gauge_along (h : X → G) {x y : X} (γ : Path x y) :
    (τ.gauge h).along γ = (h x)⁻¹ * τ.along γ * h y := rfl


/-- The gauge transformation by the constant function `1` leaves a path transport unchanged. -/
theorem gauge_one : τ.gauge (fun _ => 1) = τ :=
  ext' fun γ => by
    rw [gauge_along]
    group

/-- The gauge transform of a path transport by `h` and then by `k` is its transform by the
pointwise product `h * k`. -/
theorem gauge_gauge (h k : X → G) : (τ.gauge h).gauge k = τ.gauge fun x => h x * k x :=
  ext' fun γ => by
    simp only [gauge_along]
    group

end PathTransport

namespace CatLib.HomotopyFinite

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- Pullback of a transport functor by precomposition. -/
noncomputable def pullTransport {Y : Type*} [TopologicalSpace Y] (U : PathTransport X G) (f : C(Y, X)) :
    PathTransport Y G :=
  FundamentalGroupoid.map f ⋙ U

theorem pullTransport_along {Y : Type*} [TopologicalSpace Y] (U : PathTransport X G)
    (f : C(Y, X)) {a b : Y} (γ : Path a b) :
    (pullTransport U f).along γ = U.along (γ.map f.continuous) := rfl

end CatLib.HomotopyFinite
