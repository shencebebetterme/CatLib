/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:18:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionBlocks

/-! # Reducing a normalized triple to smaller dimension

Factor X − I, XY − X and qI − XY through their images. If the
multiplicities at 1, 1 and q sum to more than the dimension, the
central reflection strictly decreases it.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def differences (X T : End ℂ V) (q : ℂ) : Fin 3 → End ℂ V :=
  ![X - 1, T - X, q • 1 - T]

abbrev Spaces (X T : End ℂ V) (q : ℂ) (i : Fin 3) :=
  LinearMap.range (differences X T q i)

def factor (X T : End ℂ V) (q : ℂ) :
    Frame V (fun i => ↥(Spaces X T q i)) q where
  u i := (Spaces X T q i).subtype
  v i := (differences X T q i).rangeRestrict
  balance x := by
    rw [Fin.sum_univ_three]
    change (X x - x) + (T x - X x) + (q • x - T x) = _
    rw [sub_smul,one_smul]
    abel

theorem factor_full (X T : End ℂ V) (q : ℂ) : (factor X T q).Full :=
  ⟨fun _ => Subtype.val_injective,fun _ => LinearMap.surjective_rangeRestrict _⟩

theorem factor_X (X T : End ℂ V) (q : ℂ) : (factor X T q).X = X := by
  ext x
  rw [Frame.X_apply]
  exact add_sub_cancel _ _

theorem factor_T (X T : End ℂ V) (q : ℂ) : (factor X T q).T = T := by
  ext x
  rw [Frame.T_apply]
  exact sub_sub_cancel _ _

variable [FiniteDimensional ℂ V]

theorem factor_drop {X Y : End ℂ V} {q : ℂ} (big : 1 < finrank ℂ V)
    (s : (factor X (X*Y) q).Simple) (inj : Function.Injective X)
    (excess : finrank ℂ V < mult X 1 + mult Y 1 + mult (X*Y) q) :
    finrank ℂ (factor X (X*Y) q).K < finrank ℂ V := by
  have e := (factor X (X*Y) q).dimensions s big
  rw [Fin.sum_univ_three] at e
  change _ = finrank ℂ (LinearMap.range (X-1)) + finrank ℂ (LinearMap.range (X*Y-X)) +
    finrank ℂ (LinearMap.range (q • 1-X*Y)) at e
  have mid : LinearMap.ker (X*Y-X) = LinearMap.ker (Y-1) := by
    ext x
    simp [sub_eq_zero,inj.eq_iff]
  have last : LinearMap.ker (q • 1-X*Y) = LinearMap.ker (X*Y-q • 1) := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.sub_apply,
      sub_eq_zero,sub_eq_zero,eq_comm]
  have a := (X-1).finrank_range_add_finrank_ker
  have b := (X*Y-X).finrank_range_add_finrank_ker
  have c := (q • 1-X*Y).finrank_range_add_finrank_ker
  rw [mid] at b
  rw [last] at c
  unfold mult at excess
  rw [one_smul] at excess
  omega

def Statement (n : ℕ) := ∀ {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U],
  finrank ℂ U = n → ∀ A B : End ℂ U, cyclotomic A → cyclotomic B → cyclotomic (A*B) →
    simplePair A (A*B) → rigid A B (A*B) → Traces (pair A (A*B))

theorem normalized {X Y : End ℂ V} {q : ℂ} (big : 1 < finrank ℂ V)
    (a : cyclotomic X) (b : cyclotomic Y) (c : cyclotomic (X*Y))
    (s : simplePair X (X*Y)) (r : rigid X Y (X*Y)) (hq : IsOfFinOrder q)
    (excess : finrank ℂ V < mult X 1 + mult Y 1 + mult (X*Y) q)
    (ih : ∀ m < finrank ℂ V, Statement m) : Traces (pair X (X*Y)) := by
  let F := factor X (X*Y) q
  have x : F.X = X := factor_X _ _ _
  have t : F.T = X*Y := factor_T _ _ _
  have fs : F.Simple := F.simple_iff.mpr (by rwa [x,t])
  have drop : finrank ℂ F.K < finrank ℂ V := factor_drop big fs a.injective excess
  have fx : cyclotomic F.X := x.symm ▸ a
  have y : F.Y fx = Y := by
    ext v
    apply a.injective
    have p := F.XY fx
    rw [x,t] at p
    exact LinearMap.congr_fun p v
  have full : F.Full := factor_full _ _ _
  obtain ⟨a',b',c',r'⟩ := F.reflect_rigid fs big hq full fx
    (by rwa [y]) (by rwa [t]) (by rwa [y,x,t])
  have s' := F.reflect_simple (root_ne hq) fs full (F.parameter_ne_one fs big drop)
  let G := F.reflect (root_ne hq)
  have p := G.simple_iff.mp s'
  rw [← G.XY a'] at p c' r'
  have tr := ih _ drop rfl G.X (G.Y a') a' b' c' p r'
  rw [G.XY a'] at tr
  simpa only [x,t] using F.descent hq tr

end CatLib.Frobenius.Reflection
