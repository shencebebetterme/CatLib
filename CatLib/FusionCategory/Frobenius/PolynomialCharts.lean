/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:05:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrincipalCharts
public import CatLib.FusionCategory.Frobenius.IndependentRatios

/-! # Polynomial parameters for the standard charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open MvPolynomial

variable {J B R : Type} [CommRing B] [CommRing R] {e : B →+* R} {x : J → R} {D : Subring R}

def poly (e : B →+* R) (x : J → R) : Subring R := (eval₂Hom e x).range

theorem poly_scalar (e : B →+* R) (x : J → R) (b : B) : e b ∈ poly e x :=
  ⟨C b,eval₂Hom_C e x b⟩

theorem poly_coord (e : B →+* R) (x : J → R) (j : J) : x j ∈ poly e x :=
  ⟨X j,by simp⟩

theorem poly_le (sc : ∀ b, e b ∈ D) (co : ∀ j, x j ∈ D) : poly e x ≤ D := by
  rintro _ ⟨f,rfl⟩
  induction f using MvPolynomial.induction_on with
  | C b => simpa using sc b
  | add f g a b => rw [map_add]; exact D.add_mem a b
  | mul_X f j a => rw [map_mul]; exact D.mul_mem a (by simpa using co j)

theorem principal_chart {E : Type} [Fintype E] {k K : Type} [Field k] [Field K] [Algebra k K]
    {v : E → K} {a : E → Rˣ} {i : Choice E} {n : ℕ}
    (f : Flag k v i n) (compat : Compatible k v e a) :
    ∃ d, Principal (poly e (values (f.coord a))) (baseRing e (weight a) i) d := by
  let P := poly e (values (f.coord a))
  let S := baseRing e (weight a) i
  have h : P ≤ S := poly_le (base_scalar e _ i) (f.coords (chart a e i))
  have sub : P ≤ unscale P S P :=
    fun b hb => ⟨1,P.one_mem,by simp,P.one_mem,by simpa⟩
  have u : S ≤ unscale P S P :=
    f.generates compat (fun b => sub (poly_scalar _ _ b)) (fun j => sub (poly_coord _ _ j))
      (chart a e i) (fun _ => Principal.inversion)
  exact Principal.of_ratios (fun j => ((weight a i)⁻¹).val * (weight a j).val) h
    (fun T le m => base_le (fun b => le (poly_scalar _ _ b)) m)
    (fun j => u (base_ratio _ _ _ _))

/-- A polynomial chart with its particular nonvanishing polynomial. -/
structure Parameters (e : B →+* R) (x : J → R) (D : Subring R) (b : MvPolynomial J B) : Prop where
  inj : Injective (eval₂Hom e x)
  le : poly e x ≤ D
  unit : ∃ u : Rˣ, u.val = eval₂Hom e x b ∧ Principal (poly e x) D u

namespace Parameters
variable {b : MvPolynomial J B}

theorem exists_of_principal (inj : Injective (eval₂Hom e x))
    (h : ∃ d, Principal (poly e x) D d) : ∃ b, Parameters e x D b := by
  obtain ⟨d,t⟩ := h
  obtain ⟨b,e⟩ := t.mem
  exact ⟨b,inj,t.le,d,e.symm,t⟩

variable (h : Parameters e x D b)
include h

theorem nz [Nontrivial R] : b ≠ 0 := by
  obtain ⟨u,w,_⟩ := h.unit
  intro hb
  exact u.ne_zero (w.trans (hb ▸ map_zero _))

def map : MvPolynomial J B →+* D :=
  (eval₂Hom e x).codRestrict D fun a => h.le ⟨a,rfl⟩

theorem injective : Injective h.map :=
  fun _ _ m => h.inj (congrArg Subtype.val m)

theorem localization :
    let _ := h.map.toAlgebra
    IsLocalization.Away b D := by
  let _ := h.map.toAlgebra
  obtain ⟨u,e,H⟩ := h.unit
  refine IsLocalization.Away.mk b ?_ (fun s => ?_) ?_
  · apply IsUnit.of_mul_eq_one (⟨_,H.inv⟩ : D)
    exact Subtype.ext (show eval₂Hom _ _ b * (u⁻¹).val = 1 by rw [← e,Units.mul_inv])
  · obtain ⟨n,a,eq⟩ := H.clear s s.2
    exact ⟨n,a,Subtype.ext (by
      change s.val * eval₂Hom _ _ b ^ n = eval₂Hom _ _ a
      rw [← e,eq,mul_comm])⟩
  exact fun a b eq => ⟨0,by rw [h.injective eq]⟩

end Parameters

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
