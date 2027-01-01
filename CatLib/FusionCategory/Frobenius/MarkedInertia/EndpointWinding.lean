/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:44:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CircularPaths
public import CatLib.FusionCategory.Frobenius.MarkedInertia.SpecifiedDirection

/-! # The order of the endpoint via a root of a winding form
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000


open PathGeometry Travel Mixed.Loops
open scoped unitInterval
variable {n m : ℕ} {B R G : Type} [CommRing B] [CommRing R] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {D S : Subring R} [Algebra B ℂ]
    {P : Realized m e v ρ D S} {g : RingAut S} {x : Space n} {γ : Path x x}

theorem divides_of_winds {z : C(I,ℂ)} {r : ℕ} (pos : 0 < m) (h : Winding (z ^ m) 1)
    (e : (z 0)^r = (z 1)^r) : m ∣ r := by
  have t : (z ^ r : C(I,ℂ)) 0 = (z ^ r : C(I,ℂ)) 1 := by simpa using e
  have d := winding_divides (b := (1 : C(I,ℂ))) (a := 1) (k := r) pos.ne' h t
    (by rw [one_mul,← pow_mul,← pow_mul,mul_comm]) (by intro s; simp)
  simpa using d

theorem Endpoint.divides (pos : 0 < m) (l : Endpoint P γ g) {r : ℕ}
    {d : Form n} {a : S} (root : a.val ^ m = form v d)
    {b : ℂ} (ne : b ≠ 0) (turn : ∀ t, form (γ t).val d = b * (round t : ℂ))
    (fix : g (a^r) = a^r) : m ∣ r := by
  let _ := scalarTower P.params P.layer.le
  obtain ⟨u,p,act⟩ := l
  let z : C(I,ℂ) := ⟨fun t => (u t).hom a,(Point.continuous a).comp u.continuous⟩
  have loop := act (a ^ r)
  rw [fix,map_pow,map_pow] at loop
  refine divides_of_winds (z := z) pos (winds 1 ne ?_) loop.symm
  have val : a^m = form P.var d := by
    apply S.subtype_injective
    rw [map_pow,form_map]
    exact root
  intro t
  rw [ContinuousMap.pow_apply,pow_one,← turn]
  change (u t).hom a ^ m = _
  rw [← map_pow,val]
  exact (form_map (u t).hom.toRingHom _ _).trans
    (congrArg (fun q : Space n => form q.val d) (congrFun p t))

theorem self_fill (γ : Path x x) : Fills (Path.refl x) γ γ (Path.refl x) :=
  ⟨⟨fun t => γ t.2,by fun_prop⟩,fun _ => γ.source,fun _ => rfl,fun _ => rfl,fun _ => γ.target⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
