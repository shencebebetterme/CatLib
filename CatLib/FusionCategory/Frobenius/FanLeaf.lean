module

public import CatLib.FusionCategory.Frobenius.FanSupport
public import CatLib.FusionCategory.Frobenius.ReflectionCut

/-! # An exceptional chord with at most one crossing neighbor -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid OrderedCover Constituent RankOneUpdate Motion
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)
local notation "F" => Fin (n+1)
local notation "T" => chord w
local notation "σ" => ordered ρ
local notation "tr" => LinearMap.trace ℂ V

theorem moving_character_of_leaf (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    {p r : F} (gap : Gap p r) (h k : stabilizer w)
    (rank : ∀ g ∈ fanSet w p r, g ≠ h → ScalarPlusRankOne (ρ g))
    (edge : ∀ g ∈ fanSet w p r, ¬ Commute h g → g = k) :
    IntegralCharacter ((σ).comp (moving w p r).subtype) := by
  apply moving_character_of_fan ρ q
  apply trace_of_connected
  intro l hl con
  by_cases mem : h ∈ l
  case neg =>
    exact trace_of_fan_reflections ρ q gap l hl
      (fun g hg => rank g (hl g hg) (by rintro rfl; contradiction))
  have ih := fanSet_sub p r (hl h mem)
  have qh := q h (intervalGenerators_twist w ih)
  by_cases cent : ∀ g ∈ l, Commute h g
  · rw [constant_word con mem cent,map_pow]
    exact trace_pow_isIntegral_of_integral_eigenvalues _ (fun _ => qh.integral) _
  push Not at cent
  obtain ⟨b,hb,bad⟩ := cent
  have eb := edge b (hl b hb) bad
  subst b
  have ne : k ≠ h := fun e => bad (e ▸ Commute.refl _)
  have ik := fanSet_sub p r (hl k hb)
  have rk := rank k (hl k hb) ne
  let : DecidableEq (stabilizer w) := Classical.typeDecidableEq _
  let A := (l.toFinset.erase h).erase k
  have info (a) (ha : a ∈ A) : a ≠ k ∧ a ≠ h ∧ a ∈ l := by simpa [A] using ha
  apply trace_of_cut ρ (A := A) (B := {h}) _ rk _ _ _ _ l
  · intro a ha
    by_cases e : a = k
    · exact Finset.mem_insert.mpr (.inl e)
    by_cases d : a = h
    · simp [d]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_erase.mpr ⟨e,Finset.mem_erase.mpr ⟨d,ha⟩⟩))
  · intro a ha b hb'
    obtain rfl := Finset.mem_singleton.mp hb'
    exact (not_not.mp (mt (edge a (hl a (info a ha).2.2)) (info a ha).1)).symm
  · exact fun a ha => rank a (hl a (info a ha).2.2) (info a ha).2.1
  · intro b hb'
    rwa [Finset.mem_singleton.mp hb']
  · intro x hx
    have sub (g) (hg : g ∈ x) : g ∈ l ∧ g ≠ h := by
      rcases Finset.mem_insert.mp (hx (List.mem_toFinset.mpr hg)) with rfl|t
      · exact ⟨hb,ne⟩
      exact ⟨(info g t).2.2,(info g t).2.1⟩
    exact trace_of_fan_reflections ρ q gap x (fun g hg => hl g (sub g hg).1)
      (fun g hg => rank g (hl g (sub g hg).1) (sub g hg).2)
  intro x hx
  exact trace_pair_quasi ρ qh (q k (intervalGenerators_twist w ik)) rk
    (quasi_product q (intervalGenerators_pair w ih ik)) x (fun g hg =>
      (Finset.mem_insert.mp (hx (List.mem_toFinset.mpr hg))).symm.imp_left Finset.mem_singleton.mp)

omit [FiniteDimensional ℂ V] in
private theorem fan_chord {p r : F} {g : stabilizer w} (hg : g ∈ fanSet w p r) :
    ∃ i j, (i = p ∨ i = r) ∧ g = (T i j).val := by
  obtain ⟨⟨_|_,t⟩,rfl⟩ := hg
  · exact ⟨_,_,.inl rfl,rfl⟩
  exact ⟨_,_,.inr rfl,rfl⟩

private theorem cross_short {i j k z t : F} (a : Gap i j) (b : Gap j k)
    (nz : z ≠ j) (h : ¬ Apart i k z t) : t = j := by
  have m := (gap_cut a).1
  have l := (gap_cut b).1
  unfold Apart at h
  simp only [Fin.lt_def,Fin.val_min,Fin.val_max] at h
  omega

private theorem short_leaf (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    {p r a x y : F} (gap : Gap p r) (ax : Gap a x) (xy : Gap x y)
    (miss : p ≠ x ∧ r ≠ x)
    (rank : ∀ i j, i = p ∨ i = r → ¬ ScalarPlusRankOne (σ (T i j)) →
      i = a ∧ j = y ∨ i = y ∧ j = a) :
    IntegralCharacter ((σ).comp (moving w p r).subtype) := by
  by_cases h : ∀ i j, i = p ∨ i = r → ScalarPlusRankOne (σ (T i j))
  · exact moving_character ρ gap q fun t => ⟨h _ t (.inl rfl),h _ t (.inr rfl)⟩
  push Not at h
  obtain ⟨i,j,hi,hij⟩ := h
  have e := rank i j hi hij
  let z := if i = p then r else p
  apply moving_character_of_leaf ρ q gap (T a y).val (T z x).val
  · intro g hg ne
    obtain ⟨d,t,hd,rfl⟩ := fan_chord hg
    by_contra bad
    apply ne
    rcases rank d t hd bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    rw [swap]
  intro g hg bad
  obtain ⟨d,t,hd,rfl⟩ := fan_chord hg
  have cross : ¬ Apart a y d t := fun u => bad ((separated w u).map (Pure w).subtype)
  have eq := cross_short ax xy (show d ≠ x by grind) cross
  have ne : d ≠ i := by
    intro t
    subst d
    apply cross
    unfold Apart
    grind
  have dz : d = z := by unfold z; grind
  rw [dz,eq]

/-- Two successive two-strand twists may both be arbitrary. The other
chords meeting a cut outside the middle gap must be reflections. -/
theorem integralModel_adjacent_exceptions (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) (hn : 4 ≤ n)
    {a x y b : F} (ax : Gap a x) (xy : Gap x y) (yb : Gap y b)
    (rank : ∀ i j, Away x y i → ¬ ScalarPlusRankOne (σ (T i j)) →
      i = a ∧ j = y ∨ i = b ∧ j = x) : IntegralModel ρ := by
  apply integralModel_of_remote_gap ρ irr q xy
  intro p r gap hp hr
  have h (i j : F) (hi : i = p ∨ i = r) :=
    rank i j (by rcases hi with rfl|rfl <;> assumption)
  unfold Away at hp hr
  by_cases ha : p = a ∨ r = a
  · have m := (gap_cut ax).1
    have l := (gap_cut yb).1
    have s := (gap_cut gap).1
    have t := (gap_cut xy).1
    have hb : p ≠ b ∧ r ≠ b := by omega
    apply short_leaf ρ q gap ax xy ⟨hp.1,hr.1⟩
    intro i j hi bad
    exact .inl ((h i j hi bad).resolve_right (by grind))
  apply short_leaf ρ q gap xy yb ⟨hp.2,hr.2⟩
  intro i j hi bad
  exact .inr ((h i j hi bad).resolve_left (by grind))

end CatLib.Frobenius.External
