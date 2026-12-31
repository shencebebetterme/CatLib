/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:47:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PolynomialParameters

/-! # Controlling the endpoints of a family of polynomial lines -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Polynomial Filter
variable {T R K : Type} [CommRing R] [Field K] {u : Ultrafilter T}
local notation "Ω" => Germ (u : Filter T) K
local notation "π₀" => Germ.coeRingHom (R := K) (u : Filter T)

/-- Include infinity in the list of centers, using the untranslated
coordinate for that mark. -/
def includeInfinity {B : Type} (b : B → K) : Option B → K
  | some j => b j
  | none => 0

def Ready (p n : ℕ) (need : Type → ℕ) (φ : K →+* K) (g : K[X]) : Prop :=
  ∃ (I B : Type) (_ : Finite I) (_ : Finite B) (b : B → K) (a : I → K),
    need B < Nat.card I ∧ Injective a ∧ (∀ i j, a i ≠ b j) ∧
    (∀ z, g.eval z = 0 → ∃ j, z = b j) ∧
    Control p n (includeInfinity b) a φ ∧ 0 ∈ range a ∧ 1 ∈ range a

variable [Infinite K] {A : Subfield (Germ (u : Filter T) K)} (f : Polynomial (coefficients A))

theorem branch_germs (cl : IsAlgClosed A) (constants : ∀ z : K, constGerm u z ∈ A)
    (z : ∀ᶠ t in (u : Filter T), (f.map (specialize A t)).eval 0 ≠ 0)
    (M : Finset K) (m : ∀ᶠ t in (u : Filter T), ∀ i : M, (f.map (specialize A t)).eval i.val ≠ 0) :
    ∃ b : T → Fin f.natDegree → K, (∀ i, π₀ (fun t => b t i) ∈ A) ∧
      ∀ᶠ t in (u : Filter T),
        (∀ i : M, ∀ j, i.val ≠ b t j) ∧
        ∀ x, (f.map (specialize A t)).eval x = 0 → ∃ j, x = b t j := by
  have nz : f.map (generic A) ≠ 0 := fun h =>
    nonvanishing A f z (by rw [h,Polynomial.map_zero,eval_zero])
  obtain ⟨c,hc⟩ := M.finite_toSet.exists_notMem
  have roots := z.mono fun t h =>
    list_roots (show f.map (specialize A t) ≠ 0 from fun e => h (e ▸ eval_zero)) natDegree_map_le c
  obtain ⟨b,h⟩ := choose_eventually roots
  refine ⟨b,fun i => ?_, (h.and m).mono fun t k => ⟨?_,k.1.1⟩⟩
  · rcases u.em (fun t => (f.map (specialize A t)).eval (b t i) = 0) with q|q
    · exact root_mem A f cl nz q
    have e : π₀ (fun t => b t i) = constGerm u c :=
      Germ.coe_eq.mpr ((h.and q).mono fun t v => (v.1.2 i).resolve_left v.2)
    rw [e]
    exact constants _
  intro a j e
  exact (k.1.2 j).elim (fun y => k.2 a (e ▸ y)) (fun y => hc ((e.trans y) ▸ a.property))

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] {φ : T → K →+* K}

theorem ready (cl : IsAlgClosed A) (constants : ∀ z : K, constGerm u z ∈ A)
    (fix : ∀ z ∈ A, lift φ z = z)
    (z : ∀ᶠ t in (u : Filter T), (f.map (specialize A t)).eval 0 ≠ 0)
    (o : ∀ᶠ t in (u : Filter T), (f.map (specialize A t)).eval 1 ≠ 0)
    (n : ℕ) (need : Type → ℕ) :
    ∀ᶠ t in (u : Filter T), Ready p n need (φ t) (f.map (specialize A t)) := by
  obtain ⟨s,ms,hs,big,m⟩ := choose_samples A f (need (Fin f.natDegree)) z o
  obtain ⟨b,mb,h⟩ := branch_germs f cl constants z s m
  have ctr := control (p := p) (c := fun t => includeInfinity (b t))
    (d := fun _ (i : s) => i.val) A cl fix (fun
      | none => constants 0
      | some i => mb i) (fun i => constants i.val) n
  exact (h.and ctr).mono fun t k =>
    ⟨s,Fin f.natDegree,inferInstance,inferInstance,b t,Subtype.val,
      by simpa using big,Subtype.val_injective,k.1.1,k.1.2,k.2,⟨⟨0,ms⟩,rfl⟩,⟨⟨1,hs⟩,rfl⟩⟩

end CatLib.Frobenius.External.Companion.Evaluation
