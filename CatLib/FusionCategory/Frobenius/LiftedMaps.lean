/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:18:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoordinateAtlas
public import CatLib.FusionCategory.Frobenius.SectionCharts

/-! # Functoriality of the algebraic chart rings -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {r : R →+* K} {S T : Subring K} {x y : R} {m n : ℕ}
variable {J I : Type} [Fintype J] {z : J → R} {Z : I → J → Rˣ} {f : I → Rˣ}
    {U : I → Subring K} {V : I → I → Subring K}
variable [IsDomain R] [CharZero R] {U' : I → Subring K} {V' : I → I → Subring K}
    {Z' : I → J → Rˣ} {f' : I → Rˣ}

theorem Levels.torsion [NeZero (m:K)] (L : Levels p r S)
    (roots : ∀ a : K, a^m = 1 → a ∈ S) (a b : Rˣ)
    (g : b.val ∈ L.regular) (h : a.val^m = b.val^m) : a.val ∈ L.regular := by
  have eq : (a*b⁻¹).val ^ m = 1 := by rw [Units.val_mul,mul_pow,h,← mul_pow]; simp
  have u := congrArg r eq
  rw [map_pow,map_one] at u
  exact L.unit_factor (NeZero.ne _) a b g (by rw [eq]; exact L.regular.one_mem)
    (roots _ u) (roots _ (by rw [inv_pow,u,inv_one]))

namespace Frames

variable (F : Frames p r f U V Z) (G : Frames p r f' U' V' Z')

structure Map (F : Frames p r f U V Z) (G : Frames p r f' U' V' Z')
    (e : R →+* R) (s : Equiv.Perm I) : Prop where
  weight : ∀ i, e (f i).val = (f' (s i)).val
  reduce : ∀ i x, r x ∈ U i → r (e x) ∈ U' (s i)
  coord : ∀ i t, e (Z i t).val ∈ (G.atlas.chart (s i)).regular

variable {F G} {e : R →+* R} {s : Equiv.Perm I}

theorem Map.regular (a : F.Map G e s) (i : I) (h : x ∈ (F.atlas.chart i).regular) :
    e x ∈ (G.atlas.chart (s i)).regular :=
  (G.atlas.chart _).all_iff.mpr fun n => layer_map e (G.atlas.chart (s i))
    (z := values (Z i)) (a.reduce i) (a.coord i) n ((F.atlas.chart i).all_iff.mp h n)

theorem Map.section (a : F.Map G e s) (h : x ∈ F.atlas.Section n) :
    e x ∈ G.atlas.Section n := by
  intro j
  obtain ⟨i,rfl⟩ := s.surjective j
  have eq : Units.map e.toMonoidHom (f i) = f' (s i) := Units.ext (a.weight i)
  have u : e ((f i)⁻¹).val = ((f' (s i))⁻¹).val := by
    change (Units.map e.toMonoidHom ((f i)⁻¹)).val = _
    rw [map_inv,eq]
  have t := a.regular i (h i)
  rwa [scale,map_mul,map_pow,u] at t

theorem Map.local_map (a : F.Map G e s) (i : I) (h : x ∈ F.atlas.localRing i) :
    e x ∈ G.atlas.localRing (s i) := by
  obtain ⟨d,m⟩ := h
  have t := a.section m
  rw [map_mul,map_pow,a.weight] at t
  exact ⟨d,t⟩

theorem uniq [IsAdicComplete (Ideal.span {(p:R)}) R] (F : Frames p r f U V Z)
    (i : I) (e g : R →+* R) (res : ∀ x, r x ∈ U i → r (e x) = r (g x))
    (u : (m:K) ≠ 0) (h : ∀ j, e ((Z i j).val^m) = g ((Z i j).val^m))
    (hx : x ∈ F.atlas.localRing i) : e x = g x :=
  agree_tame F.red e g res u (z := values (Z i))
    (fun j => (((Z i j).isUnit.map g).map r).ne_zero) (F.chart i).mem h
    ((F.atlas.chart i).all_iff.mp (F.atlas.local_regular i hx))

end Frames

end CatLib.Frobenius.External.Companion.Specialization
