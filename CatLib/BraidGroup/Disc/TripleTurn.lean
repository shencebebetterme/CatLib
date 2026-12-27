/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/Braid/DiscMotion/{BraidRelation,TripleTwist}.
-/
module

public import CatLib.BraidGroup.Disc.Generators

/-! # Rigid half turns of three consecutive marked points

After expanding the disc, the motion has just two real-order chambers, separated by
one simultaneous three-strand crossing. The chamber formula identifies its mapping class.
-/

@[expose] public section

open Function Equiv Real Metric CatLib.PlaneConfiguration CatLib.ArtinBraid CatLib.Garside.Perm
open scoped unitInterval

namespace CatLib.DiscBraid

noncomputable section

theorem four_div_le_abs_standardCoord_sub (n : ℕ) {i m : ℕ} (h1 : m ≠ i) (h2 : m ≠ i + 1)
    (h3 : m ≠ i + 2) :
    4 / ((n : ℝ) + 1) ≤ |standardCoord n m - standardCoord n (i + 1)| := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h : standardCoord n m - standardCoord n (i + 1) =
      2 * ((m : ℝ) - i - 1) / ((n : ℝ) + 1) := by
    simp only [standardCoord]
    push_cast
    field_simp
    ring
  rw [h, abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn]
  rcases Nat.lt_or_ge m i with hlt | hge
  · have h' : (m : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h4 : i + 3 ≤ m := by omega
    have h' : (i : ℝ) + 3 ≤ m := by exact_mod_cast h4
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem norm_standardCoord_succ_add_le {n i : ℕ} (hi : i + 2 < n) :
    ‖(standardCoord n (i + 1) : ℂ)‖ + 4 / ((n : ℝ) + 1) ≤ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi' : (i : ℝ) + 3 ≤ n := by exact_mod_cast (by omega : i + 3 ≤ n)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [Complex.norm_real, Real.norm_eq_abs, standardCoord, abs_div, abs_of_pos hn, ← add_div,
    div_le_one hn]
  have h : |2 * ((i + 1 : ℕ) : ℝ) + 1 - n| ≤ n - 3 := by
    rw [abs_le]
    push_cast
    constructor <;> linarith
  linarith

noncomputable def turnConf (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) (a : ℝ) :
    DiscConf n :=
  ⟨fun k => DiscTwist.rotate (standardCoord n (i + 1)) (4 / ((n : ℝ) + 1)) a
      (standardCoord n (α k)),
    fun _ _ hjk => α.injective (Fin.val_injective ((standardCoord_strictMono n).injective
      (Complex.ofReal_injective (DiscTwist.rotate_injective _ _ _ hjk)))),
    fun k => norm_rotate_lt (by positivity) (norm_standardCoord_succ_add_le hi) a (by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_standardCoord_lt (α k).isLt)⟩

theorem continuous_turnConf (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) :
    Continuous (turnConf n i hi α) :=
  Continuous.subtype_mk (continuous_pi fun _ => DiscTwist.continuous_rotate_comp _
    continuous_const continuous_id continuous_const fun _ => by positivity) _

theorem turnConf_zero (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) :
    turnConf n i hi α 0 = stdConf n α :=
  Subtype.ext (funext fun _ => DiscTwist.rotate_zero _ _ _)

noncomputable def turnPath (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) (f : C(ℝ, ℝ))
    {x y : DiscConf n} (h0 : turnConf n i hi α (f 0) = x) (h1 : turnConf n i hi α (f 1) = y) :
    Path x y where
  toFun s := turnConf n i hi α (f s)
  continuous_toFun := (continuous_turnConf n i hi α).comp (f.continuous.comp continuous_subtype_val)
  source' := by simpa using h0
  target' := by simpa using h1

noncomputable def tripleTwistHomeo (n i : ℕ) (hi : i + 2 < n) (a : ℝ) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  DiscTwist.homeo (standardCoord n (i + 1)) (4 / ((n : ℝ) + 1)) (by positivity)
    (norm_standardCoord_succ_add_le hi) a

theorem follows_turnPath (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) (f : C(ℝ, ℝ))
    (hf : f 0 = 0) {y : DiscConf n} (h0 : turnConf n i hi α (f 0) = stdConf n α)
    (h1 : turnConf n i hi α (f 1) = y) :
    Follows (fun s : unitInterval => tripleTwistHomeo n i hi (f s))
      (turnPath n i hi α f h0 h1) := by
  refine ⟨⟨?_, fun z => Subtype.ext ?_, fun t z hz => Subtype.ext ?_⟩, fun t k z hz => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact DiscTwist.continuous_rotate_comp _ continuous_const
      (f.continuous.comp (continuous_subtype_val.comp continuous_fst))
      (continuous_subtype_val.comp continuous_snd) fun _ => by positivity
  · show DiscTwist.rotate _ _ (f ((0 : unitInterval) : ℝ)) (z : ℂ) = z
    rw [Set.Icc.coe_zero, hf, DiscTwist.rotate_zero]
  · exact DiscTwist.rotate_of_norm_eq_one (by positivity) (norm_standardCoord_succ_add_le hi) _ hz
  · show DiscTwist.rotate _ _ _ (z : ℂ) = (turnConf n i hi α (f t)).1 k
    rw [hz]
    rfl

variable {n : ℕ}

def triplePoint (i : ℕ) (t : ℝ) (k : Fin n) : ℂ :=
  if k.val = i then ⟨i+2-cos (π*t), -sin (π*t)⟩
  else if k.val = i+2 then ⟨i+2+cos (π*t),sin (π*t)⟩
  else ⟨k.val+1,0⟩

theorem turnConf_unchart (i : ℕ) (hi : i+2 < n) (s : ℝ) :
    unchart n ∘ (turnConf n i hi 1 (π*s)).1 = triplePoint i s := by
  have hc : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
  have hr : 0 < 4 / ((n:ℝ)+1) := by positivity
  have hnorm : ∀ k : ℕ, ‖(standardCoord n k : ℂ) - (standardCoord n (i + 1) : ℂ)‖ =
      |standardCoord n k - standardCoord n (i + 1)| := by
    intro k
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  funext k
  simp only [comp_apply,turnConf,Perm.one_apply, triplePoint]
  split_ifs with hk hk'
  · rw [hk, DiscTwist.rotate_of_le_half hr, Complex.exp_ofReal_mul_I]
    · simp only [unchart, standardCoord, Complex.mk_eq_add_mul_I]
      push_cast; field_simp; ring
    · have e : standardCoord n i - standardCoord n (i + 1) = -(2 / ((n : ℝ) + 1)) := by
        simp only [standardCoord]; push_cast; field_simp; ring
      rw [hnorm,e,abs_neg,abs_of_pos (by positivity)]
      exact le_of_eq (by ring)
  · rw [hk', DiscTwist.rotate_of_le_half hr, Complex.exp_ofReal_mul_I]
    · simp only [unchart, standardCoord, Complex.mk_eq_add_mul_I]
      push_cast; field_simp; ring
    · have e : standardCoord n (i+2) - standardCoord n (i + 1) = 2 / ((n : ℝ) + 1) := by
        simp only [standardCoord]; push_cast; field_simp; ring
      rw [hnorm,e,abs_of_pos (by positivity)]
      exact le_of_eq (by ring)
  · have he : DiscTwist.rotate (standardCoord n (i + 1)) (4 / ((n:ℝ)+1)) (π*s)
        (standardCoord n k) = standardCoord n k := by
      by_cases h : k.val = i+1
      · rw [h]; simp [DiscTwist.rotate]
      apply DiscTwist.rotate_of_le hr
      rw [hnorm]
      exact four_div_le_abs_standardCoord_sub n hk h hk'
    rw [he, ← chart_base k, unchart_chart]
    simp [base, Complex.mk_eq_add_mul_I]

def tripleSwap (i : ℕ) (hi : i+2 < n) : Perm (Fin n) :=
  swap ⟨i,by omega⟩ ⟨i+2,hi⟩

theorem triplePoint_one (i : ℕ) (hi : i+2 < n) :
    triplePoint i 1 = (base n).val ∘ tripleSwap i hi := by
  funext k
  simp only [comp_apply,tripleSwap,Equiv.swap_apply_def,triplePoint,base,Fin.ext_iff]
  split_ifs <;> apply Complex.ext <;> simp; ring

theorem triplePoint_zero (i : ℕ) : triplePoint i 0 = (base n).val := by
  funext k
  simp only [triplePoint,base]
  split_ifs with hk hk' <;> apply Complex.ext <;> simp_all; ring

theorem turnConf_pi (i : ℕ) (hi : i+2 < n) :
    turnConf n i hi 1 π = stdConf n (tripleSwap i hi) := by
  have h := (turnConf_unchart i hi 1).trans (triplePoint_one i hi)
  rw [mul_one] at h
  refine Subtype.ext (funext fun k => ?_)
  have he := congrArg (chart n) (congrFun h k)
  simpa only [comp_apply,chart_unchart,chart_base, stdConf_apply] using he

theorem triplePoint_left (i : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    Admits (triplePoint i t : Fin n → ℂ) 1 := by
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (x := π*t)
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hb := Real.cos_le_one (π*t)
  intro k l h
  change k < l at h
  simp only [triplePoint]
  split_ifs <;> first | omega | linarith |
    (have e : (i:ℝ)+1 ≤ l.val := (by exact_mod_cast (by omega : i+1 ≤ l.val)); linarith) |
    (have e : (i:ℝ)+3 ≤ l.val := (by exact_mod_cast (by omega : i+3 ≤ l.val)); linarith) |
    (have e : (k.val:ℝ)+1 ≤ i := (by exact_mod_cast (by omega : k.val+1 ≤ i)); linarith) |
    (have e : (k.val:ℝ) ≤ i+1 := (by exact_mod_cast (by omega : k.val ≤ i+1)); linarith) |
    (have e : (k.val:ℝ) < l.val := (by exact_mod_cast h); linarith)

theorem triplePoint_right (i : ℕ) (hi : i+2 < n) (t : ℝ) (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    Admits (triplePoint i t) (tripleSwap i hi) := by
  have he (k : Fin n) :
      (triplePoint i (1-t) (tripleSwap i hi k)).re = (triplePoint i t k).re := by
    simp only [tripleSwap,Equiv.swap_apply_def,Fin.ext_iff,triplePoint,
      show π*(1-t) = π-π*t by ring,Real.cos_pi_sub]
    split_ifs <;> try simp only at *
    all_goals first | contradiction | omega | ring
  intro k l h
  rw [← he, ← he l]
  exact triplePoint_left i (1-t) (by linarith) (by linarith) h

def tripleMidpoint (n i : ℕ) : Unordered n where
  val := triplePoint i (1/2)
  property := by
    intro k l h
    apply key_lt_iff.mpr
    rcases (triplePoint_left i (1/2) (by norm_num) le_rfl (show (1 : Perm (Fin n)) k < (1 : Perm (Fin n)) l from h)).lt_or_eq with e|e
    · exact .inl e
    refine .inr ⟨e,?_⟩
    have hkl : (k.val:ℝ) < l.val := by exact_mod_cast h
    simp only [triplePoint,show π * (1/2) = π/2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two] at e ⊢
    split_ifs at * <;> first | omega | norm_num
    all_goals simp_all
    all_goals norm_cast at e
    all_goals omega

def fullAngle : C(ℝ, ℝ) := ⟨fun t => π * t,by fun_prop⟩

def triplePath (i : ℕ) (hi : i+2 < n) :
    Path (stdConf n 1) (stdConf n (tripleSwap i hi)) :=
  turnPath n i hi 1 fullAngle
    (by change turnConf n i hi 1 (π * 0) = _; rw [mul_zero,turnConf_zero])
    (by change turnConf n i hi 1 (π * 1) = _; rw [mul_one,turnConf_pi])

theorem triplePath_follows (i : ℕ) (hi : i+2 < n) :
    Follows (fun s : I => tripleTwistHomeo n i hi (π*s)) (triplePath i hi) :=
  follows_turnPath _ _ _ _ fullAngle (mul_zero _) _ _

def tripleHalfTwist (n i : ℕ) (hi : i + 2 < n) :
    discHomeoGroup (standardPunctures n) :=
  ⟨tripleTwistHomeo n i hi π, by
    have h := (triplePath_follows i hi).mem_discHomeoGroup (range_stdConf n 1) (range_stdConf n _)
    simpa only [Set.Icc.coe_one,mul_one] using h⟩

theorem triplePath_class (i : ℕ) (hi : i+2 < n) :
    loop (expandStrands (triplePath i hi)).forget = geometric (tripleSwap i hi)⁻¹ := by
  apply two_chambers (triplePoint i) _ _ (tripleMidpoint n i) rfl (triplePoint_zero i)
    (triplePoint_one i hi) (triplePoint_left i) (triplePoint_right i hi)
  · intro t
    rw [expandStrands_forget,← turnConf_unchart i hi t]
    rfl
  · have e : (triplePoint i : ℝ → Fin n → ℂ) =
        fun t => (inPlane (turnConf n i hi 1 (π*t))).val :=
      funext fun _ => (turnConf_unchart _ hi _).symm
    rw [e]
    exact continuous_subtype_val.comp (continuous_inPlane.comp
      ((continuous_turnConf n i hi 1).comp (show Continuous fun t : ℝ => π*t by fun_prop)))
  · intro t
    rw [← turnConf_unchart i hi t]
    exact (inPlane _).property

theorem geometric_tripleSwap {m : ℕ} (i j : Fin m) (hij : i.val + 1 = j)
    (hi : i.val + 2 < m+1) :
    geometric (tripleSwap i.val hi)⁻¹ =
      geometric (adjSwap i) * (geometric (adjSwap j) * geometric (adjSwap i)) := by
  have he : (tripleSwap i.val hi)⁻¹ = adjSwap i * adjSwap j * adjSwap i := by
    rw [tripleSwap,Equiv.swap_inv]
    ext k
    simp only [Perm.mul_apply,adjSwap_val,Equiv.swap_apply_def,Fin.ext_iff]
    split_ifs <;> try simp only
    all_goals omega
  rw [he, ← mul_assoc, ← geometric_mul_adjSwap, ← geometric_mul_adjSwap] <;>
    simp only [Fin.lt_def, Perm.mul_apply, Fin.val_castSucc, Fin.val_succ, adjSwap_val] <;>
    split_ifs <;> omega

theorem mk_halfTwist_mul_mul_eq_mk_tripleHalfTwist (n : ℕ) (i j : Fin (n - 1))
    (hij : (i : ℕ) + 1 = j) (hi : (i : ℕ) + 2 < n) :
    (QuotientGroup.mk (halfTwist n i) * QuotientGroup.mk (halfTwist n j) *
        QuotientGroup.mk (halfTwist n i) : ↥(discHomeoGroup (standardPunctures n)) ⧸
          Homeomorph.isotopicToOne (discHomeoGroup (standardPunctures n))) =
      QuotientGroup.mk (tripleHalfTwist n i hi) := by
  cases n with
  | zero => omega
  | succ m =>
    have he := toDisc_of_motion (β := GroupOn.σ i * GroupOn.σ j * GroupOn.σ i)
      (triplePath _ hi) (by
        rw [triplePath_class, geometric_tripleSwap i j hij hi]
        simp only [map_mul, GroupOn.reverse_σ, MulOpposite.unop_mul, MulOpposite.unop_op,
          artinEquiv_generator,halfTwist_class])
    rw [map_mul,map_mul,toDisc_generator,toDisc_generator,
      motionClass_eq_of_follows _ _ (triplePath_follows _ hi)] at he
    refine he.trans (congrArg _ (Subtype.ext ?_))
    change tripleTwistHomeo (m+1) i hi (π*((1 : I) : ℝ)) = tripleTwistHomeo (m+1) i hi π
    rw [Set.Icc.coe_one,mul_one]

end
end CatLib.DiscBraid
