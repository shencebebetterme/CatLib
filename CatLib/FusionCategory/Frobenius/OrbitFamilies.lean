/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:09:22 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrbitCoordinates
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Families of linear systems on the character group

A generic property holds wherever one nonzero element of the domain
does not vanish. Every finite conjunction of such properties holds
both at an orbit sample and at a torsion specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
variable {X Y Z I : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

abbrev Point (κ : ℂ ≃+* PadicAlgCl ℓ) := Coordinates κ →ₐ[ℂ] ℂ

def Generic (P : Point κ → Prop) :=
  ∃ a : Coordinates κ, a ≠ 0 ∧ ∀ φ : Point κ, φ a ≠ 0 → P φ

variable {P Q : Point κ → Prop}

theorem Generic.and (h : Generic P) (k : Generic Q) :
    Generic (fun φ => P φ ∧ Q φ) := by
  obtain ⟨a,na,ha⟩ := h
  obtain ⟨b,nb,hb⟩ := k
  refine ⟨a*b,mul_ne_zero na nb,fun φ e => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at e
  exact ⟨ha _ e.1,hb _ e.2⟩

theorem Generic.mono (h : Generic P) (t : ∀ φ, P φ → Q φ) : Generic Q := by
  obtain ⟨a,na,ha⟩ := h
  exact ⟨a,na,fun φ n => t _ (ha _ n)⟩

theorem Generic.pair (h : Generic P) :
    ∃ j χ, P (atTime κ j) ∧ P (atRoots κ χ) := by
  obtain ⟨a,na,ha⟩ := h
  obtain ⟨⟨j,m⟩,⟨χ,t⟩⟩ := simultaneous κ na
  exact ⟨j,χ,ha _ m,ha _ t⟩

def Varies (f : Point κ → X) := ∀ l : Dual ℂ X, ∃ a : Coordinates κ, ∀ φ, l (f φ) = φ a

namespace Varies

variable {u v : Point κ → X} {w : Point κ → Y}

theorem const (x : X) : Varies (κ := κ) (fun _ => x) := fun l =>
  ⟨algebraMap ℂ _ (l x),fun φ => (φ.commutes _).symm⟩

theorem scalar (a : Coordinates κ) : Varies (fun φ : Point κ => φ a) := by
  intro l
  refine ⟨a * algebraMap ℂ _ (l 1),fun φ => ?_⟩
  rw [map_mul,φ.commutes,Algebra.algebraMap_self_apply,
    ← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem add (h : Varies u) (k : Varies v) : Varies (fun φ => u φ + v φ) := by
  intro l
  obtain ⟨a,p⟩ := h l
  obtain ⟨b,q⟩ := k l
  exact ⟨a+b,fun φ => by rw [map_add,p,q,map_add]⟩

theorem sub (h : Varies u) (k : Varies v) : Varies (fun φ => u φ - v φ) := by
  intro l
  obtain ⟨a,p⟩ := h l
  obtain ⟨b,q⟩ := k l
  exact ⟨a-b,fun φ => by rw [map_sub,p,q,map_sub]⟩

theorem smul {c : Point κ → ℂ} (a : Varies c) (h : Varies u) :
    Varies (fun φ => c φ • u φ) := by
  intro l
  obtain ⟨b,p⟩ := h l
  obtain ⟨d,q⟩ := a (LinearMap.id)
  exact ⟨d*b,fun φ => by rw [map_smul,smul_eq_mul,p,map_mul,← q,LinearMap.id_apply]⟩

theorem map (h : Varies u) (l : X →ₗ[ℂ] Y) : Varies (fun φ => l (u φ)) :=
  fun f => h (f.comp l)

theorem sum {u : I → Point κ → X} (s : Finset I) (h : ∀ i ∈ s, Varies (u i)) :
    Varies (fun φ => ∑ i ∈ s, u i φ) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (κ := κ) (0:X))
  | insert i s ni ih =>
    simp only [Finset.sum_insert ni]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem linear [FiniteDimensional ℂ X] {f : Point κ → X →ₗ[ℂ] Y}
    (h : ∀ x, Varies (fun φ => f φ x)) (k : Varies u) :
    Varies (fun φ => f φ (u φ)) := by
  let b := finBasis ℂ X
  have e (φ : Point κ) : f φ (u φ) = ∑ i, b.coord i (u φ) • f φ (b i) := by
    conv => lhs; rw [← b.sum_repr (u φ)]
    simp only [map_sum,map_smul,Basis.coord_apply]
  simp_rw [e]
  exact sum _ fun i _ => (k.map (b.coord i)).smul (h _)

theorem linearForm [FiniteDimensional ℂ X] {f : Point κ → Dual ℂ X}
    (h : ∀ x, Varies (fun φ => f φ x)) : Varies f := by
  intro l
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℂ X).surjective l
  exact h x LinearMap.id

end Varies

end CatLib.Frobenius.Growth.Torus
