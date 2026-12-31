/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:10:07 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrbitFamilies

/-! # Constant rank on a common open set

The equations can be indexed by an infinite set. We take a maximal
independent family at one point of maximal rank. The determinant on a
fixed choice of dual coordinates keeps that family independent.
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


theorem independent_open [Fintype I] {u : Point κ → I → X}
    (h : ∀ i, Varies (fun φ => u φ i))
    {φ₀ : Point κ} (li : LinearIndependent ℂ (u φ₀)) :
    Generic (fun φ => LinearIndependent ℂ (u φ)) := by
  let b := Basis.span li
  obtain ⟨g,e⟩ := b.equivFun.toLinearMap.exists_extend
  choose a ha using fun i j => h i ((LinearMap.proj j).comp g)
  let M : Matrix I I (Coordinates κ) := Matrix.of a
  have t (φ : Point κ) : M.map φ = Matrix.of (fun i j => g (u φ i) j) := by
    ext i j
    exact (ha i j φ).symm
  have m : M.map φ₀ = 1 := by
    rw [t]
    ext i j
    have k : g (u φ₀ i) = b.equivFun (b i) := by
      have w := LinearMap.congr_fun e (b i)
      rw [LinearMap.comp_apply,Submodule.subtype_apply] at w
      rw [show (b i).val = u φ₀ i by rw [show b = Basis.span li from rfl,Basis.span_apply]] at w
      exact w
    simp only [Matrix.of_apply,k,Basis.equivFun_self,Matrix.one_apply]
  refine ⟨M.det,?_,fun φ p => ?_⟩
  · intro z
    have nz : φ₀ M.det = 1 := (RingHom.map_det φ₀.toRingHom M).trans
      (by change (M.map φ₀).det = 1; rw [m,Matrix.det_one])
    rw [z,map_zero] at nz
    exact zero_ne_one nz
  · have ne : (M.map φ).det ≠ 0 := by
      rw [← show φ M.det = (M.map φ).det from RingHom.map_det φ.toRingHom M]
      exact p
    rw [t] at ne
    exact LinearIndependent.of_comp g (Matrix.linearIndependent_rows_of_det_ne_zero ne)

theorem rank_open [FiniteDimensional ℂ X] {u : Point κ → I → X}
    (h : ∀ i, Varies (fun φ => u φ i)) :
    ∃ d : ℕ, Generic (fun φ => finrank ℂ (Submodule.span ℂ (range (u φ))) = d) := by
  let r (φ : Point κ) := finrank ℂ (Submodule.span ℂ (range (u φ)))
  have bdd : BddAbove (range r) :=
    ⟨finrank ℂ X,by rintro _ ⟨φ,rfl⟩; exact Submodule.finrank_le _⟩
  obtain ⟨φ₀,p⟩ := Nat.sSup_mem (show (range r).Nonempty from ⟨_,atTime κ 0,rfl⟩) bdd
  obtain ⟨J,v,_,m,li⟩ := exists_linearIndependent' ℂ (u φ₀)
  let := li.finite
  let := Fintype.ofFinite J
  refine ⟨r φ₀,(independent_open (u := fun φ => u φ ∘ v) (fun i => h _) li).mono ?_⟩
  intro φ l
  apply le_antisymm
  · rw [p]
    exact le_csSup bdd (mem_range_self φ)
  calc
    _ = Fintype.card J := by
      dsimp only [r]
      rw [← m]
      exact (linearIndependent_iff_card_eq_finrank_span.mp li).symm
    _ = _ := linearIndependent_iff_card_eq_finrank_span.mp l
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (range_comp_subset_range _ _))

def solutions (L : I → X →ₗ[ℂ] Y) : Submodule ℂ X := ⨅ i, (L i).ker

theorem solutions_iff {L : I → X →ₗ[ℂ] Y} {x : X} :
    x ∈ solutions L ↔ ∀ i, L i x = 0 := by
  simp only [solutions,Submodule.mem_iInf,LinearMap.mem_ker]

theorem nullity_open [FiniteDimensional ℂ X] {L : Point κ → I → X →ₗ[ℂ] Y}
    (h : ∀ i x, Varies (fun φ => L φ i x)) :
    ∃ d : ℕ, Generic (fun φ => finrank ℂ (solutions (L φ)) = d) := by
  let u (φ : Point κ) (i : I × Dual ℂ Y) := i.2.comp (L φ i.1)
  have a (i) : Varies (fun φ => u φ i) :=
    Varies.linearForm fun x => (h i.1 x).map i.2
  obtain ⟨r,p⟩ := rank_open (u := u) a
  refine ⟨finrank ℂ X - r,p.mono ?_⟩
  intro φ t
  have e : solutions (L φ) = (Submodule.span ℂ (range (u φ))).dualCoannihilator := by
    ext x
    rw [solutions_iff,← SetLike.mem_coe,Submodule.coe_dualCoannihilator_span]
    constructor
    · rintro hx _ ⟨i,rfl⟩
      simp only [u,LinearMap.comp_apply,hx,map_zero]
    exact fun hx i => (forall_dual_apply_eq_zero_iff ℂ _).mp fun l =>
      hx (u φ (i,l)) (mem_range_self _)
  rw [e,← t,← Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span ℂ (range (u φ))),Nat.add_sub_cancel_left]

end CatLib.Frobenius.Growth.Torus
