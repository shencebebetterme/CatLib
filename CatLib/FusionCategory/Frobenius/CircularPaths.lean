/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:45:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MonodromyBraids
public import CatLib.FusionCategory.Frobenius.TransversePaths

/-! # Monodromy of commuting circular motions -/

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
open scoped unitInterval
variable {X Q : Type} [TopologicalSpace X] [Group Q]


def round : Path (1 : Circle) 1 where
  toFun t := ⟨circuit t,mem_sphere_zero_iff_norm.mpr (norm_circuit _)⟩
  continuous_toFun := (continuous_circuit.comp continuous_subtype_val).subtype_mk _
  source' := Circle.ext (by change circuit (0 : I).val = 1; simp)
  target' := Circle.ext (by change circuit (1 : I).val = 1; simp)

theorem round_value (t) : (round t : ℂ) = circuit t := rfl

def travel (F : C(Circle,X)) := round.map F.continuous

def around (T : Reading X Q) (F : C(Circle,X)) : Q := walk T (travel F)

theorem around_const (T : Reading X Q) (x : X) : around T (ContinuousMap.const Circle x) = 1 :=
  walk_refl T x

theorem around_ext (T : Reading X Q) {F G : C(Circle,X)}
    (e : ∀ t, F t = G t) : around T F = around T G :=
  congrArg (around T) (ContinuousMap.ext e)

variable (T : Reading X Q) {A B D : C(Circle,X)}

theorem around_pair (U : C(Circle × Circle,X))
    (a : ∀ t, U (t,1) = A t) (b : ∀ t, U (1,t) = B t) (d : ∀ t, U (t,t) = D t) :
    around T D = around T A * around T B := by
  let x := U (1,1)
  let p : Path x x := round.map (U.continuous.comp (continuous_id.prodMk continuous_const))
  let q : Path x x := round.map (U.continuous.comp (continuous_const.prodMk continuous_id))
  let r : Path x x := round.map (U.continuous.comp (continuous_id.prodMk continuous_id))
  have F : Fills p q (Path.refl x) r := by
    let M (s : I × I) := U (round s.1,round (s.1 * s.2))
    refine ⟨⟨M,U.continuous.comp ((round.continuous.comp continuous_fst).prodMk
      (round.continuous.comp (continuous_fst.mul continuous_snd)))⟩,?_,?_,?_,?_⟩
    · intro t; change U (round t,round (t*0)) = U (round t,1); rw [mul_zero,round.source]
    · intro t; change U (round 1,round (1*t)) = U (1,round t); rw [one_mul,round.target]
    · intro t; change U (round 0,round (0*t)) = U (1,1); rw [zero_mul,round.source]
    intro t; change U (round t,round (t*1)) = U (round t,round t); rw [mul_one]
  have eq := square T F
  rw [walk_refl,one_mul,walk_ext T (p := p) (q := travel A) (fun t => a (round t)),
    walk_ext T (p := q) (q := travel B) (fun t => b (round t)),
    walk_ext T (p := r) (q := travel D) (fun t => d (round t))] at eq
  exact eq.symm

theorem around_split (U : C(Circle × Circle,X))
    (a : ∀ t, U (t,1) = A t) (b : ∀ t, U (1,t) = B t) (d : ∀ t, U (t,t) = D t)
    {m : ℕ} (l : around T A ^ m = 1) (r : around T B ^ m = 1) :
    around T D ^ m = 1 := by
  have e := around_pair T U a b d
  have t := around_pair T (U.comp ⟨Prod.swap,continuous_swap⟩) b a d
  have c : Commute (around T A) (around T B) := e.symm.trans t
  rw [e,c.mul_pow,l,r,one_mul]

def many (F : C(Circle,X)) (m : ℕ) : C(Circle,X) :=
  ⟨fun t => F (t ^ m),F.continuous.comp (continuous_id.pow _)⟩

theorem around_many (F : C(Circle,X)) (m : ℕ) : around T (many F m) = around T F ^ m := by
  induction m with
  | zero =>
    rw [pow_zero,← around_const T (F 1)]
    exact around_ext T (fun t => by simp [many])
  | succ m ih =>
    rw [pow_succ,← ih]
    exact around_pair T (⟨fun t => F (t.1^m*t.2),by fun_prop⟩)
      (fun t => by simp [many]) (fun t => by simp) fun t => by simp [many,pow_succ]

def backwards (F : C(Circle,X)) : C(Circle,X) := ⟨fun t => F t⁻¹,F.continuous.comp continuous_inv⟩

theorem around_backwards (F : C(Circle,X)) : around T (backwards F) = (around T F)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← around_const T (F 1)]
  exact (around_pair T (⟨fun t => F (t.1/t.2),by fun_prop⟩)
    (fun t => by simp) (fun t => by simp [backwards]) fun t => by simp).symm

open Mixed.Loops

def firstCircle : C(I,ℂ) := ⟨fun t => circuit t,continuous_circuit.comp continuous_subtype_val⟩

theorem first_change : Complex.logChange firstCircle = phase := by
  change Complex.logChange (fun t : I => Complex.exp (((2 * Real.pi * t.val : ℝ) : ℂ)
    * Complex.I)) = phase
  rw [Complex.logChange_exp (by fun_prop)]
  simp [phase]

theorem winds {x : C(I,ℂ)} (m : ℕ) {c : ℂ} (ne : c ≠ 0)
    (eq : ∀ t, x t = c * (round t : ℂ) ^ m) : Winding x m := by
  refine ⟨fun t => by rw [eq]; exact mul_ne_zero ne (pow_ne_zero _ (Circle.coe_ne_zero _)),
    by rw [eq,eq,round.source,round.target],?_⟩
  have e : ⇑x = fun t => c * (firstCircle ^ m : C(I,ℂ)) t :=
    funext fun t => by rw [eq,ContinuousMap.pow_apply]; rfl
  rw [e,Complex.logChange_const_mul ne (firstCircle ^ m : C(I,ℂ)).continuous
    (fun t => by rw [ContinuousMap.pow_apply]; exact pow_ne_zero _ (circuit_ne_zero t)),
    log_power (x := firstCircle) (fun t => circuit_ne_zero t),first_change]

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
