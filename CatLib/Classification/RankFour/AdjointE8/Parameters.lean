/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:02:48 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Fibonacci
public import CatLib.Classification.RankFour.AdjointE8.Conjugates
public import CatLib.NumberTheory.ReciprocalPair

/-! # The eight dimension and monodromy parameters of adjoint E₈

The signed character gives the dimension of the central Fibonacci
generator as a cubic in the global dimension. At each of the four
global dimensions, the two possible monodromies are reciprocal. The
pair is invariant under tensor equivalence and transforms naturally
under scalar conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory FusionTable FusionCenter ModelDimension Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

local notation "L" => Model.adjointE8.table_laws

/-- Spherical dimension of the Fibonacci label as a function of the
intrinsic global dimension. -/
def goldenCharacter (d : ℂ) : ℂ := (270 - 210*d + 41*d^2 - d^3) / 15

theorem goldenCharacter_eq {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = Model.adjointE8.table)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    goldenCharacter (TensorCategory.globalDim ℂ C) = pivotalDimension ℂ p (e 1).rep := by
  let := Fintype.ofEquiv _ e
  have w := (Character.ofTable h p).coordinates.1
  rw [FusionCategory.intrinsicDim_eq ℂ C (fun i => p.iso.app i.rep),
    spherical_dimension_sum ℂ p hs,← character_dimension h p]
  change goldenCharacter (Character.ofTable h p).D = (Character.ofTable h p).a
  unfold goldenCharacter
  rw [← w]
  ring

/-- The two numerical invariants of an adjoint E₈ tensor category. -/
@[ext] structure Parameter where
  dimension : ℂ
  scalar : ℂ
  root : aeval dimension (principal .adjointE8) = 0
  primitive : IsPrimitiveRoot scalar 5
  equation : scalar^2 + goldenCharacter dimension * scalar + 1 = 0

/-- The parameter carried by a realization. -/
def parameter (P : Realization ℂ L) : Parameter where
  dimension := TensorCategory.globalDim ℂ P.C
  scalar := (intrinsic_phase P.table_eq).choose
  root := (dimensions (C := P.C) ⟨P.identification⟩).1
  primitive := (intrinsic_phase P.table_eq).choose_spec.1.1
  equation := by
    obtain ⟨p,hs,_⟩ := spherical (C := P.C) ⟨P.identification⟩
    obtain ⟨t,_,m,eq⟩ := phase_relation P.table_eq p hs
    rw [goldenCharacter_eq P.table_eq p hs,
      monodromy_unique P.table_eq (intrinsic_phase P.table_eq).choose_spec.1.2 m]
    exact eq

theorem parameter_monodromy (P : Realization ℂ L) :
    HasCentralMonodromy (P.labels 1).rep (parameter P).scalar :=
  (intrinsic_phase P.table_eq).choose_spec.1.2

theorem parameter_eq_of_equivalence (P Q : Realization ℂ L)
    (e : TensorCategory.IsTensorEquivalent ℂ P.C Q.C) : parameter P = parameter Q :=
  Parameter.ext e.globalDim_eq
    (phase_eq_of_equivalence P Q (parameter_monodromy P) (parameter_monodromy Q) e)

theorem parameter_conjugate (P : Realization ℂ L) (σ : ℂ ≃+* ℂ) :
    (parameter (P.conjugate σ)).dimension = σ (parameter P).dimension ∧
    (parameter (P.conjugate σ)).scalar = σ (parameter P).scalar :=
  ⟨conjugate_globalDim (C := P.C) σ,monodromy_unique (P.conjugate σ).table_eq
    (parameter_monodromy (P.conjugate σ)) ((parameter_monodromy P).conjugate σ)⟩

theorem not_equivalent_star (P : Realization ℂ L) :
    ¬ TensorCategory.IsTensorEquivalent ℂ P.C (P.conjugate starRingAut).C :=
  not_equivalent_conjugate P (parameter_monodromy P) (parameter P).primitive

theorem parameter_model :
    (parameter realization).scalar = phase :=
  monodromy_unique realization.table_eq (parameter_monodromy realization) central_phase

namespace Parameter

def inverse (p : Parameter) : Parameter where
  dimension := p.dimension
  scalar := p.scalar⁻¹
  root := p.root
  primitive := p.primitive.inv
  equation := by
    have n := p.primitive.ne_zero (by decide)
    field_simp
    linear_combination p.equation

theorem ne_inverse (p : Parameter) : p ≠ p.inverse :=
  fun h => Complex.primitive_ne_inv (by decide) p.primitive (congrArg scalar h)

theorem same_dimension (p q : Parameter) :
    p.dimension = q.dimension ↔ p = q ∨ p = q.inverse := by
  refine ⟨fun h => ?_, ?_⟩
  · have v := p.equation
    rw [h] at v
    exact (reciprocal_roots v q.equation).imp (Parameter.ext h)
      (fun eq => Parameter.ext h (eq_inv_of_mul_eq_one_left eq))
  · rintro (rfl | rfl) <;> rfl

/-- The quartic parameter obtained on forgetting the lift. -/
def forget (p : Parameter) : {z : ℂ // aeval z (principal .adjointE8) = 0} :=
  ⟨p.dimension,p.root⟩

theorem forget_surjective : Function.Surjective forget := by
  rintro ⟨z,hz⟩
  obtain ⟨σ,hσ⟩ := (dimension_iff_conjugate z).mp hz
  exact ⟨parameter (realization.conjugate σ.toRingEquiv), Subtype.ext hσ⟩

theorem card_fiber (z : {z : ℂ // aeval z (principal .adjointE8) = 0}) :
    Nat.card {p : Parameter // p.forget = z} = 2 := by
  obtain ⟨p,rfl⟩ := forget_surjective z
  let pair : Finset Parameter := {p,p.inverse}
  let e : {q : Parameter // q.forget = p.forget} ≃ pair :=
    Equiv.subtypeEquivRight fun q => by
      rw [Subtype.ext_iff]
      change q.dimension = p.dimension ↔ q ∈ ({p,p.inverse} : Finset Parameter)
      rw [same_dimension,Finset.mem_insert,Finset.mem_singleton]
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_pair p.ne_inverse]

theorem card : Nat.card Parameter = 8 := by
  let Z := {z : ℂ // aeval z (principal .adjointE8) = 0}
  let : Finite Z := (Nat.card_pos_iff.mp (show 0 < Nat.card Z by
    rw [show Nat.card Z = 4 from card_adjointE8_roots]
    decide)).2
  let := Fintype.ofFinite Z
  let : ∀ z : Z, Finite {p : Parameter // p.forget = z} := fun z =>
    (Nat.card_pos_iff.mp ((card_fiber z).symm ▸ (by decide : 0 < 2))).2
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv forget).symm, Nat.card_sigma]
  simp only [card_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card,card_adjointE8_roots]

private theorem orient (p q : Parameter) (hq : q.dimension = perron) :
    ∃ σ : ℂ ≃+* ℂ, σ p.dimension = q.dimension ∧ σ p.scalar = q.scalar := by
  obtain ⟨τ,e⟩ := principal_conjugate _ p.root q.root
  have a := congrArg τ p.equation
  simp only [goldenCharacter,map_add,map_mul,map_one,map_zero,map_pow,map_sub,map_div₀,map_ofNat,e] at a
  rcases reciprocal_roots a q.equation with h|h
  · exact ⟨τ.toRingEquiv,e,h⟩
  · refine ⟨τ.toRingEquiv.trans starRingAut,?_,?_⟩
    · change starRingAut (τ p.dimension) = _
      rw [e,hq]
      exact Complex.conj_ofReal _
    · change starRingAut (τ p.scalar) = _
      rw [eq_inv_of_mul_eq_one_left h,
        Complex.inv_eq_conj (q.primitive.norm'_eq_one (by decide))]
      exact star_star _

/-- The eight possible parameters form one orbit. -/
theorem transitive (p q : Parameter) :
    ∃ σ : ℂ ≃+* ℂ, σ p.dimension = q.dimension ∧ σ p.scalar = q.scalar := by
  obtain ⟨z,ez⟩ := forget_surjective ⟨perron,(dimensions represents).2⟩
  have hz : z.dimension = perron := congrArg Subtype.val ez
  obtain ⟨σ,hd,hs⟩ := orient p z hz
  obtain ⟨τ,kd,ks⟩ := orient q z hz
  exact ⟨σ.trans τ.symm, τ.symm_apply_eq.mpr (hd.trans kd.symm),
    τ.symm_apply_eq.mpr (hs.trans ks.symm)⟩

/-- Every pair is realized by a conjugate of the concrete E₈ module model. -/
theorem realized (p : Parameter) :
    ∃ σ : ℂ ≃+* ℂ, parameter (realization.conjugate σ) = p := by
  obtain ⟨σ,hd,hs⟩ := transitive (parameter realization) p
  obtain ⟨d,s⟩ := parameter_conjugate realization σ
  exact ⟨σ,Parameter.ext (d.trans hd) (s.trans hs)⟩

end Parameter
end CatLib.RankFour.AdjointE8
