/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:19:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticWeights
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Geometric irreducibility without the trace formula

A line in the geometric commutant stable under Frobenius is stable
under the arithmetic group. Any nonzero element of such a line is
invertible by arithmetic irreducibility. It must commute with every
element of nonzero trace. An irreducible geometric source has a
nonzero trace on each coset, so comparison on a dense set rules out
a nontrivial character on the line.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set

variable {H V W K L : Type} [Group H] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
  [NormedField K] [NormedField L] {κ : ℂ →+* K} {ι : ℂ →+* L}
  {ρ : Representation ℂ H V}

theorem nonzero_on_coset {G : Type} [Group G] {s : G →* H}
    (ir : (pull ρ s).IsIrreducible) (x : H) :
    ∃ g : G, character ρ (s g * x) ≠ 0 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (pull ρ s).asModule
  by_contra! vanish
  let f := (LinearMap.trace ℂ V).comp (LinearMap.mulRight ℂ (ρ x))
  have h : Submodule.span ℂ (range (pull ρ s)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change LinearMap.trace ℂ V (ρ (s g) * ρ x) = 0
    rw [← map_mul ρ]
    exact vanish g
  rw [span_operators _ ir] at h
  have e : LinearMap.trace ℂ V (ρ x⁻¹ * ρ x) = 0 := h (Submodule.mem_top)
  rw [← map_mul ρ,inv_mul_cancel,map_one ρ,LinearMap.trace_one] at e
  exact (Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := V)).ne') e

private theorem line_fixed {T : End ℂ V} (ne : T ≠ 0) (ir : ρ.IsIrreducible)
    (line : ∀ x, ∃ a : ℂ, (ρ.linHom ρ) x T = a • T)
    (x : H) (nz : character ρ x ≠ 0) : (ρ.linHom ρ) x T = T := by
  have comm (x : H) : ∃ a : ℂ, ρ x * T = a • (T * ρ x) := by
    obtain ⟨a,e⟩ := line x
    change ρ x * (T * ρ x⁻¹) = a • T at e
    refine ⟨a,?_⟩
    rw [← smul_mul_assoc,← e,mul_assoc,mul_assoc,← map_mul ρ,inv_mul_cancel,map_one,mul_one]
  let U : Subrepresentation ρ := ⟨LinearMap.range T,by
    rintro g _ ⟨v,rfl⟩
    obtain ⟨a,h⟩ := comm g
    exact ⟨a • ρ g v,by rw [map_smul]; exact (LinearMap.congr_fun h v).symm⟩⟩
  have sur : Function.Surjective T := by
    rcases eq_bot_or_eq_top U with h|h
    · exact (ne (LinearMap.range_eq_bot.mp (congrArg Subrepresentation.toSubmodule h))).elim
    exact LinearMap.range_eq_top.mp (congrArg Subrepresentation.toSubmodule h)
  let S := (LinearEquiv.ofInjectiveEndo T (LinearMap.injective_iff_surjective.mpr sur)).symm
  have l : S.toLinearMap * T = 1 := LinearMap.ext fun v => S.apply_symm_apply v
  have r : T * S.toLinearMap = 1 := LinearMap.ext fun v => S.symm_apply_apply v
  obtain ⟨a,e⟩ := comm x
  have tr : character ρ x = a * character ρ x := by
    unfold character
    conv_lhs => rw [← mul_one (ρ x),← r,← mul_assoc,e,smul_mul_assoc,map_smul,
      mul_assoc,LinearMap.trace_mul_comm ℂ T,mul_assoc,l,mul_one,smul_eq_mul]
  have eq := mul_right_cancel₀ nz (tr.symm.trans (one_mul _).symm)
  rw [eq,one_smul] at e
  change ρ x * (T * ρ x⁻¹) = T
  rw [← mul_assoc,e,mul_assoc,← map_mul ρ,mul_inv_cancel,map_one,mul_one]

omit [FiniteDimensional ℂ V] in
private theorem fixed_iff (x : H) (T : End ℂ V) :
    (ρ.linHom ρ) x T = T ↔ T * ρ x = ρ x * T := by
  change ρ x * (T * ρ x⁻¹) = T ↔ _
  constructor
  · intro h
    conv_lhs => rw [← h,mul_assoc,mul_assoc,← map_mul ρ,inv_mul_cancel,map_one,mul_one]
  intro h
  rw [← mul_assoc,← h,mul_assoc,← map_mul ρ,mul_inv_cancel,map_one,mul_one]

private theorem trace_inj_iff [Nontrivial V] :
    degreeZero ρ = 1 ↔ ∀ T : End ℂ V, LinearMap.trace ℂ V T = 0 →
      (∀ x, (ρ.linHom ρ) x T = T) → T = 0 := by
  let tr : ρ.IntertwiningMap ρ →ₗ[ℂ] ℂ := {
    toFun := fun T => LinearMap.trace ℂ V T.toLinearMap
    map_add' := fun T U => map_add (LinearMap.trace ℂ V) T.toLinearMap U.toLinearMap
    map_smul' := fun a T => map_smul (LinearMap.trace ℂ V) a T.toLinearMap }
  have p : tr 1 ≠ 0 := by
    change LinearMap.trace ℂ V 1 ≠ 0
    rw [LinearMap.trace_one]
    exact Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := V)).ne'
  have ne : (1 : ρ.IntertwiningMap ρ) ≠ 0 := fun e => p (by rw [e,map_zero])
  rw [degreeZero,finrank_eq_one_iff_of_nonzero' 1 ne]
  constructor
  · intro h T ht fixed
    let U : ρ.IntertwiningMap ρ := ⟨T,fun g => (fixed_iff g T).mp (fixed g)⟩
    obtain ⟨z,hz⟩ := h U
    have e : tr U = 0 := ht
    rw [← hz,map_smul,smul_eq_mul] at e
    rw [(mul_eq_zero.mp e).resolve_right p,zero_smul] at hz
    exact congrArg (fun f : ρ.IntertwiningMap ρ => f.toLinearMap) hz.symm
  intro h U
  let a := tr U / tr 1
  let X := a • (1 : ρ.IntertwiningMap ρ) - U
  have ker : tr X = 0 := by
    simp only [X,a,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ p,sub_self]
  have zero : X = 0 := Representation.IntertwiningMap.ext (h X.toLinearMap ker fun g =>
    (fixed_iff g _).mpr (LinearMap.ext (Representation.IntertwiningMap.isIntertwining ρ ρ X g)))
  exact ⟨a,sub_eq_zero.mp zero⟩

variable {B : Type} [Group B] [TopologicalSpace B] {φ : B ≃ₜ* B}
  {A : ArithmeticAction φ}

private theorem stable_line {R : Representation ℂ A.Total W}
    (c : PlaceContinuous ι R) {v : W} (ne : v ≠ 0)
    (geo : ∀ g, R (A.embed g) v = v)
    (frob : ∃ a : ℂ, R (A.sectionMap frobenius) v = a • v) :
    ∀ x, ∃ a : ℂ, R x v = a • v := by
  let Q := (ℂ ∙ v).mkQ
  have key (x) : Q (R x v) = 0 ↔ ∃ a : ℂ, R x v = a • v := by
    change Submodule.Quotient.mk (R x v) = (0 : W ⧸ (ℂ ∙ v)) ↔ _
    rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have all (z : ProInt) : ∃ a : ℂ, R (A.sectionMap z) v = a • v := by
    apply proInt_induction (C := fun z => ∃ a : ℂ, R (A.sectionMap z) v = a • v)
      _ _ _ _ frob z
    · simp_rw [← key]
      exact (((c.comp A.continuous_section).map (LinearMap.applyₗ v)).map Q).closed_equal
        (PlaceContinuous.const 0)
    · exact ⟨1,by rw [map_one,map_one,End.one_apply,one_smul]⟩
    · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨b*a,by rw [map_mul,map_mul,End.mul_apply,hb,map_smul,ha,mul_smul]⟩
    rintro x ⟨a,ha⟩
    have h : a • R (A.sectionMap x⁻¹) v = v := by
      rw [map_inv,← map_smul,← ha,Representation.inv_self_apply]
    have nz : a ≠ 0 := fun e => ne (by rw [e,zero_smul] at h; exact h.symm)
    exact ⟨a⁻¹,((inv_smul_eq_iff₀ nz).mpr h.symm).symm⟩
  intro x
  have eq : A.embed (A.left x) * A.sectionMap (A.right x) = x :=
    SemidirectProduct.inl_left_mul_inr_right _
  obtain ⟨a,h⟩ := all (A.right x)
  exact ⟨a,by rw [← eq,map_mul,End.mul_apply,h,map_smul,geo]⟩

variable [IsTopologicalGroup B] {π τ : Representation ℂ A.Total V} {D : Set A.Total}

private theorem line_trivial (d : Dense D) (c : PlaceContinuous κ π)
    (ir : (pull π A.embed).IsIrreducible)
    (t : PlaceContinuous ι τ) (i : τ.IsIrreducible)
    (h : ∀ x ∈ D, character π x = character τ x)
    {T : End ℂ V} (ne : T ≠ 0)
    (geo : ∀ g, (τ.linHom τ) (A.embed g) T = T)
    (frob : ∃ a : ℂ, (τ.linHom τ) (A.sectionMap frobenius) T = a • T) :
    ∀ x, (τ.linHom τ) x T = T := by
  have line := stable_line t.linHom ne geo frob
  have closed := (t.linHom.apply (PlaceContinuous.const T)).closed_equal
    (PlaceContinuous.const T)
  intro x
  obtain ⟨g,hg⟩ := nonzero_on_coset ir x
  have op : IsOpen {z | character π z ≠ 0} := by
    simpa only [character,Ne,Set.compl_ofPred,κ.injective.eq_iff] using
      (isClosed_eq (c (LinearMap.trace ℂ V)) (continuous_const (y := κ 0))).isOpen_compl
  have a : (τ.linHom τ) (A.embed g * x) T = T := by
    apply closure_minimal (s := {z | character π z ≠ 0} ∩ D) _ closed
      (op.inter_closure ⟨hg,d _⟩)
    intro z hz
    exact line_fixed ne i line z ((h z hz.2) ▸ hz.1)
  rw [map_mul,End.mul_apply] at a
  have e := congrArg ((τ.linHom τ) (A.embed g)⁻¹) (a.trans (geo g).symm)
  rwa [Representation.inv_self_apply,Representation.inv_self_apply] at e

/-- Comparing traces on a dense set already detects geometric
irreducibility when the target is arithmetically irreducible. -/
theorem ArithmeticAction.geometric_irreducible (d : Dense D)
    (c : PlaceContinuous κ π) (ir : (pull π A.embed).IsIrreducible)
    (t : PlaceContinuous ι τ) (i : τ.IsIrreducible)
    (h : ∀ x ∈ D, character π x = character τ x) : (pull τ A.embed).IsIrreducible := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A.Total) τ.asModule
  have ss : τ.IsSemisimpleRepresentation := by
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    have : IsSimpleModule (MonoidAlgebra ℂ A.Total) τ.asModule := inferInstance
    infer_instance
  have norm : NormalImage A.embed := A.normal (s := MonoidHom.id B) denseRange_id
  apply irreducible_of_degreeZero (norm.semisimple t ss)
  let R := τ.linHom τ
  let X : Submodule ℂ (End ℂ V) := {
    carrier := {T | LinearMap.trace ℂ V T = 0 ∧ ∀ g, R (A.embed g) T = T}
    zero_mem' := ⟨map_zero _,fun g => map_zero _⟩
    add_mem' := fun {T U} a b => ⟨by rw [map_add,a.1,b.1,add_zero],
      fun g => by rw [map_add,a.2 g,b.2 g]⟩
    smul_mem' := fun a _ h => ⟨by rw [map_smul,h.1,smul_zero],
      fun g => by rw [map_smul,h.2 g]⟩ }
  apply trace_inj_iff.mpr
  intro T ht tf
  by_contra hn
  have mem : T ∈ X :=
    ⟨ht,fun g => (fixed_iff _ _).mpr ((fixed_iff (ρ := pull τ A.embed) g T).mp (tf g))⟩
  have : Nontrivial X := ⟨⟨⟨T,mem⟩,0,fun e => hn (congrArg Subtype.val e)⟩⟩
  let y := A.sectionMap frobenius
  have stable : ∀ U ∈ X, R y U ∈ X := by
    intro U hu
    constructor
    · change LinearMap.trace ℂ V (τ y * (U * τ y⁻¹)) = 0
      rw [LinearMap.trace_mul_comm ℂ (τ y),mul_assoc,← map_mul τ,
        inv_mul_cancel,map_one,mul_one]
      exact hu.1
    intro g
    have mem : y⁻¹ * A.embed g * y ∈ A.right.ker := by
      have m : A.right (A.embed g) = 1 := rfl
      rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,m,mul_one,inv_mul_cancel]
    rw [A.ker_right] at mem
    obtain ⟨b,hb⟩ := mem
    rw [← End.mul_apply,← map_mul R,show A.embed g * y = y * A.embed b by
      rw [hb,← mul_assoc,mul_inv_cancel_left],map_mul,End.mul_apply,hu.2 b]
  obtain ⟨zeta,e⟩ := End.exists_eigenvalue ((R y).restrict stable)
  obtain ⟨U,hU⟩ := e.exists_hasEigenvector
  have ne : U.val ≠ 0 := fun z => hU.2 (Subtype.ext z)
  have eig : R y U.val = zeta • U.val := congrArg Subtype.val hU.apply_eq_smul
  have fix := line_trivial d c ir t i h ne U.property.2 ⟨zeta,eig⟩
  exact ne (trace_inj_iff.mp (degreeZero_one i) U.val U.property.1 fix)

end CatLib.Frobenius.External.Companion
