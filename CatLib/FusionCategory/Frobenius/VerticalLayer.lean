/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:47:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RefinedField

/-! # Bounding the lifted ring at a Gauss point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

open Mixed IsLocalRing
variable {M} {N : Type} [Field N] [Algebra ℂ N]
    {V : ValuationSubring ℂ} {W : ValuationSubring N}
namespace FieldData
variable (F : FieldData M N) (s : ∀ b : B, algebraMap B ℂ b ∈ V) (r : Gauss V W F.z)

theorem layer_polynomial (b : MvPolynomial (Fin n) B) :
    F.fromLayer (Subring.inclusion P.layer.le (P.params.map b)) =
      eval₂Hom ((algebraMap ℂ N).comp (algebraMap B ℂ)) F.z b := by
  induction b using MvPolynomial.induction_on with
  | C c => rw [P.params.constant,eval₂Hom_C]; exact F.layer_constant c
  | add f g a b => rw [map_add,map_add,map_add,map_add,a,b]
  | mul_X f i h =>
    rw [map_mul,map_mul,map_mul,map_mul,h,eval₂Hom_X',P.params.variable_map]
    exact congrArg _ (F.layer_var i)

include r

theorem value_form (b : Form n) : W.valuation (form F.z b) = 1 := by
  let d : MvPolynomial (Fin n) V := form X b
  have eq : atVars V F.z d = form F.z b := by
    rw [show d = form X b from rfl,form_map,
      show atVars V F.z ∘ X = F.z from funext fun _ => by simp [atVars]]
  rw [← eq]
  apply r.norm_one
  unfold d
  rw [form_map,show MvPolynomial.map (residue V) ∘ X = (X : Fin n → MvPolynomial (Fin n)
    (ResidueField V)) by funext; simp]
  rcases b with _|(_|e)
  · exact one_ne_zero
  · let j : Fin n := ⟨0,F.positive⟩
    let t := fun i => if i = j then (1 : ResidueField V) else 0
    intro h
    have u := congrArg (MvPolynomial.eval t) h
    simp [form,t] at u
  exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne e.2)

include s

theorem polynomial_bounded (b : MvPolynomial (Fin n) B) :
    F.fromLayer (Subring.inclusion P.layer.le (P.params.map b)) ∈ W := by
  rw [F.layer_polynomial]
  exact poly_le (D := W.toSubring) (e := (algebraMap ℂ N).comp (algebraMap B ℂ))
    (fun b => (r.regular _).mpr (s b)) r.vars ⟨b,rfl⟩

theorem bounded_base (a : O) : F.fromLayer (Subring.inclusion P.layer.le a) ∈ W := by
  obtain ⟨i,b,h⟩ := P.params.frac a
  have z := (W.valuation_le_one_iff _).mpr (F.polynomial_bounded s r b)
  have t : W.valuation (F.fromLayer (Subring.inclusion P.layer.le
      (P.params.map (product n B)))) = 1 := by
    rw [F.layer_polynomial,product_eval,map_prod]
    exact Finset.prod_eq_one fun _ _ => F.value_form r _
  rw [← h,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,t,one_pow,mul_one] at z
  exact (W.valuation_le_one_iff _).mp z

theorem layer_bounded (a : S') : F.fromLayer a ∈ W := by
  let π := (F.fromLayer.comp (Subring.inclusion P.layer.le)).codRestrict W.toSubring
    (F.bounded_base s r)
  have h : (Subring.inclusion P.layer.le).IsIntegralElem a :=
    RingHom.IsIntegralElem.of_map (g := S'.subtype) S'.subtype_injective (P.layer.integral _ a.2)
  have t : IsIntegral W (F.fromLayer a) :=
    RingHom.IsIntegralElem.of_comp (f := π) (g := W.subtype) (h.map F.fromLayer)
  obtain ⟨x,e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral t
  exact e ▸ x.property

end FieldData

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
