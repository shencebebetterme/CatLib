/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1163–1164.
-/
module

public import CatLib.Topology.Homotopy.Radial

@[expose] public section

/-! # Change of base point by attaching a collar to a generalized loop -/

universe u₁

namespace HomotopyGroup

open Topology Topology.Homotopy unitInterval Cube.Relative CatLib.Cube

noncomputable section

variable {n : ℕ}
variable {X : Type u₁} [TopologicalSpace X]

/-- The collar family: at time `t`, the map `F t` shrunk into the inner cube `rad ≤ A t`, and
the radial profile `G t` on the collar `rad ≥ A t`. -/
def collar (A : C(I, ℝ)) (hA : ∀ t, 0 < A t) (F : C(I × I^(Fin n), X)) (G : C(I × ℝ, X))
    (hFG : ∀ t c, c ∈ Cube.boundary (Fin n) → F (t, c) = G (t, A t)) :
    C(I × I^(Fin n), X) where
  toFun q := if rad q.2 ≤ A q.1 then F (q.1, scl (A q.1) q.2) else G (q.1, rad q.2)
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (continuous_rad.comp continuous_snd)
      (A.continuous.comp continuous_fst) ?_
    · exact F.continuous.comp (continuous_fst.prodMk (continuous_scl
        (A.continuous.comp continuous_fst) (fun q => (hA q.1).ne') continuous_snd))
    · exact G.continuous.comp (continuous_fst.prodMk (continuous_rad.comp continuous_snd))
    · intro q hq
      rw [hFG q.1 _ ((mem_boundary_iff _).2 (by rw [rad_scl (hA _) hq.le, hq,
        div_self (hA _).ne'])), hq]

/-- The value of the collar family. -/
theorem collar_apply (A : C(I, ℝ)) (hA : ∀ t, 0 < A t) (F : C(I × I^(Fin n), X))
    (G : C(I × ℝ, X)) (hFG : ∀ t c, c ∈ Cube.boundary (Fin n) → F (t, c) = G (t, A t))
    (t : I) (c : I^(Fin n)) : collar A hA F G hFG (t, c) =
      if rad c ≤ A t then F (t, scl (A t) c) else G (t, rad c) :=
  rfl

/-- Two collar families agree at two times where their data agree. -/
theorem collar_eq {A A' : C(I, ℝ)} {hA : ∀ t, 0 < A t} {hA' : ∀ t, 0 < A' t}
    {F F' : C(I × I^(Fin n), X)} {G G' : C(I × ℝ, X)}
    {hFG : ∀ t c, c ∈ Cube.boundary (Fin n) → F (t, c) = G (t, A t)}
    {hFG' : ∀ t c, c ∈ Cube.boundary (Fin n) → F' (t, c) = G' (t, A' t)} {t t' : I}
    (eA : A t = A' t') (eF : ∀ c, F (t, c) = F' (t', c)) (eG : ∀ r, G (t, r) = G' (t', r))
    (c : I^(Fin n)) : collar A hA F G hFG (t, c) = collar A' hA' F' G' hFG' (t', c) := by
  rw [collar_apply, collar_apply, eA, eF, eG]

/-- On the boundary of the cube, the collar family takes the value of its profile at one. -/
theorem collar_boundary {A : C(I, ℝ)} {hA : ∀ t, 0 < A t} (hA1 : ∀ t, A t ≤ 1)
    {F : C(I × I^(Fin n), X)} {G : C(I × ℝ, X)}
    {hFG : ∀ t c, c ∈ Cube.boundary (Fin n) → F (t, c) = G (t, A t)} (t : I)
    {c : I^(Fin n)} (hc : c ∈ Cube.boundary (Fin n)) : collar A hA F G hFG (t, c) = G (t, 1) := by
  have hr := (mem_boundary_iff c).1 hc
  rw [collar_apply, hr]
  split_ifs with h
  · have h1 : A t = 1 := le_antisymm (hA1 t) h
    have hs : scl (A t) c ∈ Cube.boundary (Fin n) := by
      rw [mem_boundary_iff, rad_scl (hA t) (by rw [hr]; exact h), hr, h1, div_one]
    rw [hFG t _ hs, h1]
  · rfl

/-- A homotopy rel the boundary of the cube, from a family with the right ends. -/
def homotopyRelOf {p q : C(I^(Fin n), X)} (K : C(I × I^(Fin n), X)) (h0 : ∀ c, K (0, c) = p c)
    (h1 : ∀ c, K (1, c) = q c)
    (hS : ∀ t, ∀ c ∈ Cube.boundary (Fin n), K (t, c) = p c) :
    p.HomotopyRel q (Cube.boundary (Fin n)) where
  toContinuousMap := K
  map_zero_left := h0
  map_one_left := h1
  prop' t c hc := hS t c hc

variable {x₀ x₁ : X}

/-- The constant factor one half. -/
def half : C(I, ℝ) := ContinuousMap.const I (1 / 2)

/-- The radial profile of the transport: `γ` run from the outer boundary (`rad = 1`, at `x₀`)
inwards to the inner cube (`rad = 1/2`, at `x₁`). -/
def profile (γ : Path x₀ x₁) : C(I × ℝ, X) :=
  ⟨fun q => γ (clamp (2 - 2 * q.2)), γ.continuous.comp (clamp.continuous.comp
    (continuous_const.sub (continuous_const.mul continuous_snd)))⟩

/-- The transport family: a family `F` of maps that are `x₁` on the boundary, shrunk into the
inner half-cube, with `γ` on the collar. -/
def transportFamily (γ : Path x₀ x₁) (F : C(I × I^(Fin n), X))
    (hF : ∀ t c, c ∈ Cube.boundary (Fin n) → F (t, c) = x₁) : C(I × I^(Fin n), X) :=
  collar half (fun _ => by norm_num [half]) F (profile γ) (fun t c hc => by
    rw [hF t c hc]
    show x₁ = γ (clamp (2 - 2 * (1 / 2)))
    rw [show (2 : ℝ) - 2 * (1 / 2) = 1 by norm_num, clamp_of_one_le le_rfl, γ.target])

/-- The transport family is `x₀` on the boundary. -/
theorem transportFamily_boundary (γ : Path x₀ x₁) (F : C(I × I^(Fin n), X))
    (hF : ∀ t c, c ∈ Cube.boundary (Fin n) → F (t, c) = x₁) (t : I) {c : I^(Fin n)}
    (hc : c ∈ Cube.boundary (Fin n)) : transportFamily γ F hF (t, c) = x₀ := by
  rw [transportFamily, collar_boundary (fun _ => by norm_num [half]) t hc]
  show γ (clamp (2 - 2 * 1)) = x₀
  rw [show (2 : ℝ) - 2 * 1 = 0 by norm_num, clamp_zero, γ.source]

/-- Two transport families agree at two times where their maps agree. -/
theorem transportFamily_congr (γ : Path x₀ x₁) {F F' : C(I × I^(Fin n), X)}
    {hF : ∀ t c, c ∈ Cube.boundary (Fin n) → F (t, c) = x₁}
    {hF' : ∀ t c, c ∈ Cube.boundary (Fin n) → F' (t, c) = x₁} {t t' : I}
    (eF : ∀ c, F (t, c) = F' (t', c)) (c : I^(Fin n)) :
    transportFamily γ F hF (t, c) = transportFamily γ F' hF' (t', c) := by
  unfold transportFamily
  exact collar_eq (A := half) (A' := half) (F := F) (F' := F') (G := profile γ)
    (G' := profile γ) (t := t) (t' := t') rfl eF (fun _ => rfl) c

/-- The transport of an `n`-loop at `x₁` to an `n`-loop at `x₀` along `γ : Path x₀ x₁`. -/
def transportLoop (γ : Path x₀ x₁) (p : Ω^ (Fin n) X x₁) : Ω^ (Fin n) X x₀ :=
  ⟨(transportFamily γ (p.1.comp ContinuousMap.snd) fun _ c hc => p.2 c hc).curry 0,
    fun _ hc => transportFamily_boundary γ (p.1.comp ContinuousMap.snd)
      (fun _ c hc => p.2 c hc) 0 hc⟩

/-- A transported loop is the transport family of the constant family at time zero. -/
theorem transportLoop_eq (γ : Path x₀ x₁) (p : Ω^ (Fin n) X x₁) (c : I^(Fin n)) :
    transportLoop γ p c =
      transportFamily γ (p.1.comp ContinuousMap.snd) (fun _ c hc => p.2 c hc) (0, c) :=
  rfl

/-- The value of a transported loop. -/
theorem transportLoop_apply (γ : Path x₀ x₁) (p : Ω^ (Fin n) X x₁) (c : I^(Fin n)) :
    transportLoop γ p c =
      if rad c ≤ 1 / 2 then p (scl (1 / 2) c) else γ (clamp (2 - 2 * rad c)) :=
  rfl

/-- Transport along `γ : Path x₀ x₁` on `πₙ`, from `x₁` to `x₀`. -/
def transport (γ : Path x₀ x₁) (n : ℕ) : π_ n X x₁ → π_ n X x₀ :=
  Quotient.map' (transportLoop γ) fun p q ⟨H⟩ => ⟨homotopyRelOf
    (transportFamily γ H.toContinuousMap fun t c hc => (H.eq_fst t hc).trans (p.2 c hc))
    (fun c => (transportFamily_congr γ (F' := p.1.comp ContinuousMap.snd)
      (hF' := fun _ c hc => p.2 c hc) (t := 0) (t' := 0) (fun c => H.apply_zero c) c).trans
      (transportLoop_eq γ p c).symm)
    (fun c => (transportFamily_congr γ (F' := q.1.comp ContinuousMap.snd)
      (hF' := fun _ c hc => q.2 c hc) (t := 1) (t' := 0) (fun c => H.apply_one c) c).trans
      (transportLoop_eq γ q c).symm)
    (fun t c hc => (transportFamily_boundary γ _ _ t hc).trans
      ((transportFamily_boundary γ (p.1.comp ContinuousMap.snd) (fun _ c hc => p.2 c hc) 0
        hc).symm.trans (transportLoop_eq γ p c).symm))⟩

/-- `transport` on the class of a loop. -/
theorem transport_mk (γ : Path x₀ x₁) (p : Ω^ (Fin n) X x₁) :
    transport γ n (Quotient.mk' p) = Quotient.mk' (transportLoop γ p) :=
  rfl

/-- The profile of the first stage of the homotopy from `transport γ.symm ∘ transport γ` to the
identity: `γ` out and back on the collar `rad ≥ 1/4`, pulled to `x₁` as `t` grows. -/
def backForthProfile (γ : Path x₀ x₁) : C(I × ℝ, X) :=
  ⟨fun q => γ (clamp (max (max (2 * q.2 - 1) (2 - 4 * q.2)) q.1)),
    γ.continuous.comp (clamp.continuous.comp
      ((((continuous_const.mul continuous_snd).sub continuous_const).max
        (continuous_const.sub (continuous_const.mul continuous_snd))).max
          (continuous_subtype_val.comp continuous_fst)))⟩

/-- The constant factor one quarter. -/
def quarter : C(I, ℝ) := ContinuousMap.const I (1 / 4)

/-- The factor growing from one quarter to one. -/
def grow : C(I, ℝ) := ⟨fun t => 1 / 4 + 3 / 4 * (t : ℝ), by fun_prop⟩

/-- The first stage: `γ` out and back on the collar, pulled to `x₁`. -/
def backForth1 (γ : Path x₀ x₁) (p : Ω^ (Fin n) X x₁) : C(I × I^(Fin n), X) :=
  collar quarter (fun _ => by norm_num [quarter]) (p.1.comp ContinuousMap.snd)
    (backForthProfile γ) fun t c hc => by
      show p.1 c = γ (clamp (max (max (2 * (1 / 4) - 1) (2 - 4 * (1 / 4))) (t : ℝ)))
      rw [clamp_of_one_le (le_max_of_le_left (le_max_of_le_right (by norm_num))), γ.target]
      exact p.2 c hc

/-- The second stage: the loop, shrunk into the inner cube `rad ≤ 1/4`, grown back. -/
def backForth2 (p : Ω^ (Fin n) X x₁) : C(I × I^(Fin n), X) :=
  collar grow (fun t => by show 0 < 1 / 4 + 3 / 4 * (t : ℝ); linarith [nonneg t])
    (p.1.comp ContinuousMap.snd) (ContinuousMap.const _ x₁) fun _ c hc => p.2 c hc

/-- The first stage starts at the transport back and forth. -/
theorem backForth1_zero (γ : Path x₀ x₁) (p : Ω^ (Fin n) X x₁) (c : I^(Fin n)) :
    backForth1 γ p (0, c) = transportLoop γ.symm (transportLoop γ p) c := by
  rw [transportLoop_apply, transportLoop_apply]
  show (if rad c ≤ 1 / 4 then p (scl (1 / 4) c)
      else γ (clamp (max (max (2 * rad c - 1) (2 - 4 * rad c)) (0 : ℝ)))) = _
  by_cases h1 : rad c ≤ 1 / 4
  · have h2 : rad c ≤ 1 / 2 := by linarith
    have h3 : rad (scl (1 / 2) c) ≤ 1 / 2 := by
      rw [rad_scl (by norm_num) h2]; linarith
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, scl_scl (by norm_num) h2]
    norm_num
  · by_cases h2 : rad c ≤ 1 / 2
    · have e : rad (scl (1 / 2) c) = 2 * rad c := by
        rw [rad_scl (by norm_num) h2]; ring
      have h3 : ¬ rad (scl (1 / 2) c) ≤ 1 / 2 := by rw [e]; linarith
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, e,
        max_eq_right (show 2 * rad c - 1 ≤ 2 - 4 * rad c by linarith),
        max_eq_left (show (0 : ℝ) ≤ 2 - 4 * rad c by linarith)]
      ring_nf
    · rw [ite_eq_right h1, ite_eq_right h2, Path.symm_apply, Function.comp_apply, symm_clamp,
        max_eq_left (show 2 - 4 * rad c ≤ 2 * rad c - 1 by linarith),
        max_eq_left (show (0 : ℝ) ≤ 2 * rad c - 1 by linarith)]
      ring_nf

/-- The first stage ends where the second begins. -/
theorem backForth1_one (γ : Path x₀ x₁) (p : Ω^ (Fin n) X x₁) (c : I^(Fin n)) :
    backForth1 γ p (1, c) = backForth2 p (0, c) := by
  unfold backForth1 backForth2
  refine collar_eq (A := quarter) (A' := grow) (F := p.1.comp ContinuousMap.snd)
    (F' := p.1.comp ContinuousMap.snd) (G := backForthProfile γ)
    (G' := ContinuousMap.const _ x₁) (t := 1) (t' := 0) ?_ (fun _ => rfl) (fun r => ?_) c
  · show (1 / 4 : ℝ) = 1 / 4 + 3 / 4 * ((0 : I) : ℝ)
    simp
  · show γ (clamp (max (max (2 * r - 1) (2 - 4 * r)) ((1 : I) : ℝ))) = x₁
    rw [clamp_of_one_le (le_max_of_le_right (by simp)), γ.target]

/-- The second stage ends at the loop. -/
theorem backForth2_one (p : Ω^ (Fin n) X x₁) (c : I^(Fin n)) : backForth2 p (1, c) = p c := by
  show (if rad c ≤ 1 / 4 + 3 / 4 * ((1 : I) : ℝ) then p (scl (1 / 4 + 3 / 4 * ((1 : I) : ℝ)) c)
    else x₁) = p c
  rw [Set.Icc.coe_one, show (1 / 4 : ℝ) + 3 / 4 * 1 = 1 by norm_num, ite_eq_left (rad_le_one c),
    scl_one]

/-- Transport back and forth along a path is the identity on `πₙ`. -/
theorem transport_symm_transport (γ : Path x₀ x₁) (n : ℕ) (a : π_ n X x₁) :
    transport γ.symm n (transport γ n a) = a := by
  induction a using Quotient.inductionOn' with
  | h p =>
    have hb1 : ∀ t : I, ∀ c ∈ Cube.boundary (Fin n), backForth1 γ p (t, c) = x₁ := by
      intro t c hc
      unfold backForth1
      rw [collar_boundary (fun _ => by norm_num [quarter]) t hc]
      show γ (clamp (max (max (2 * 1 - 1) (2 - 4 * 1)) (t : ℝ))) = x₁
      rw [clamp_of_one_le (le_max_of_le_left (le_max_of_le_left (by norm_num))), γ.target]
    have hb2 : ∀ t : I, ∀ c ∈ Cube.boundary (Fin n), backForth2 p (t, c) = x₁ := by
      intro t c hc
      unfold backForth2
      exact collar_boundary (fun t => by
        show 1 / 4 + 3 / 4 * (t : ℝ) ≤ 1; linarith [le_one t]) t hc
    have H1 : ContinuousMap.HomotopyRel (transportLoop γ.symm (transportLoop γ p)).1
        ((backForth1 γ p).curry 1) (Cube.boundary (Fin n)) :=
      homotopyRelOf (backForth1 γ p) (backForth1_zero γ p) (fun _ => rfl)
        fun t c hc => (hb1 t c hc).trans ((transportLoop γ.symm (transportLoop γ p)).2 c hc).symm
    have H2 : ContinuousMap.HomotopyRel ((backForth1 γ p).curry 1) p.1
        (Cube.boundary (Fin n)) :=
      homotopyRelOf (backForth2 p) (fun c => (backForth1_one γ p c).symm) (backForth2_one p)
        fun t c hc => (hb2 t c hc).trans (hb1 1 c hc).symm
    exact Quotient.sound ⟨H1.trans H2⟩

/-- Transport along `γ` on `πₙ` as an equivalence, with inverse the transport along `γ.symm`. -/
def transportEquiv (γ : Path x₀ x₁) (n : ℕ) : π_ n X x₁ ≃ π_ n X x₀ where
  toFun := transport γ n
  invFun := transport γ.symm n
  left_inv := transport_symm_transport γ n
  right_inv b := by
    have := transport_symm_transport γ.symm n b
    rwa [Path.symm_symm] at this

end

end HomotopyGroup
