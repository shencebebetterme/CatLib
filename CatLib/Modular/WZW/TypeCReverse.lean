module

public import CatLib.Modular.WZW.TypeCOrbit
public import CatLib.Modular.WZW.TypeOne
public import CatLib.TensorCategory.ChevalleyCriterion

/-! # Reversing a symplectic vector step

In a minuscule orbit all Dynkin coordinates are between −1 and 1. Thus
the functional dual to a basis vector of antidominant weight is highest.
For the symplectic vector orbit this gives a self-dual module and reverses
a split summand by the tensor adjunction, before passage to the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Weight
variable {t : DynkinType} {k : ℕ} (a b : Weight t k) (ha : a.IsMinuscule)

theorem minuscule_dual_highest (x : a.Orbit) (hx : t.dynkinCoordinates x.val = -b.degree) :
    GradedHighest b.val ((a.minusculeModule ha)ᘁ) (((a.minusculeModule ha)ᘁ).p.basis x) := by
  let V := (a.minusculeModule ha)ᘁ
  have d : V.p.degree x = b.degree := by
    change -t.dynkinCoordinates x.val = _
    rw [hx, neg_neg]
  have bound (j : V.Index) (i : Fin t.rank) :
      -1 ≤ V.p.degree j i ∧ V.p.degree j i ≤ 1 := by
    have h := a.orbit_bound ha j i
    change -1 ≤ -t.dynkinCoordinates (j : a.Orbit).val i ∧
      -t.dynkinCoordinates (j : a.Orbit).val i ≤ 1
    omega
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, V.p.basis.ne_zero x, ?_⟩
  · have h := V.p.toral x
    rw [d] at h
    exact h
  · intro i n hn
    apply V.p.basis.ext_elem
    intro j
    rw [map_zero, Finsupp.zero_apply]
    by_contra h
    have e := congrFun (V.p.shift .pos i n x j h) i
    rw [d, Pi.add_apply, DynkinType.displacement_pos, DynkinType.cartan_diag] at e
    have := bound j i
    unfold degree at e
    omega
  · intro i n hn
    apply V.p.basis.ext_elem
    intro j
    rw [map_zero, Finsupp.zero_apply]
    by_contra h
    have e := congrFun (V.p.shift .neg i n x j h) i
    rw [d, Pi.add_apply, DynkinType.displacement_neg, DynkinType.cartan_diag] at e
    have := bound j i
    unfold degree at e
    omega
  · exact (V.p.proj_basis _ x).trans (ite_eq_left d)

include ha in
theorem minuscule_dual (x : a.Orbit) (hx : t.dynkinCoordinates x.val = -b.degree) :
    Nonempty (a.integrableModuleᘁ ≅ b.integrableModule) := by
  let : Simple ((a.minusculeModule ha)ᘁ) :=
    simple_rightDual_of_simple ℂ (a.minusculeModule ha)
  exact ⟨(typeOne (t.quantumDatum k)).isoMk
    ((dualIso (a.simpleIsoMinuscule a.realizable ha)).symm ≪≫
      (b.simpleIso b.realizable (a.minuscule_dual_highest b ha x hx)).symm)⟩

end Weight

namespace TypeC
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => DynkinType.C n hn
local notation "V" => Weight.integrableModule (exterior hn hk 1)

theorem vector_self_dual : Nonempty ((V)ᘁ ≅ (V)) := by
  let z : Fin n := ⟨0,by omega⟩
  refine Weight.minuscule_dual _ _ (vector_minuscule hn hk)
    ⟨_,vector_mem hn hk (false,z)⟩ ?_
  rw [Equiv.apply_symm_apply, vector_degree hn hk z rfl]
  rfl

theorem reverse_vector (a c : Weight (T) k)
    (hr : Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (V)))) :
    ∃ f : a.integrableModule ⟶ c.integrableModule ⊗ (V), f ≠ 0 := by
  obtain ⟨p⟩ := hr
  obtain ⟨e⟩ := vector_self_dual hn hk
  let F := tensorRightHomEquiv a.integrableModule (V) ((V)ᘁ) c.integrableModule
  let E := whiskerLeftIso c.integrableModule e
  by_contra! hz
  have h : F p.r = F 0 := (cancel_mono E.hom).mp
    ((hz _).trans (hz _).symm)
  have : Simple c.integrableModule := c.simple_integrableModule
  exact id_nonzero c.integrableModule (by rw [← p.retract, F.injective h, comp_zero])

end TypeC
end CatLib.WZW
