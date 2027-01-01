/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:08:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.TameFrobenius
public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedAction

/-! # Prime Frobenius acts by the prescribed power on rational directions
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open ColoredBraid Sphere ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] (M : Detectors.Frame (colorConstants w l) K)
    (Y : RootFrame (colorExtension w l))

local notation "𝕜" => AlgebraicClosure l

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP l p]
    (T : PrimeAction (colorConstants w l) p)
    {φ : (colorChart w l).tameGroup p ≃ₜ* (colorChart w l).tameGroup p}
variable {M Y}
variable {hn : (n:AlgebraicClosure l) ≠ 0} {q : stabilizer w →* (colorChart w l).tameGroup p}
    {i : Choice (Form n)} {Z : Set (Form n)} {c : Form n → AlgebraicClosure l} {d : Form n}
    {s : Equiv.Perm (Fin n)} {S : Set (Fin n)} {e : Edge n} {b : stabilizer w}

omit [IsAlgClosed K] [Fact p.Prime] [CharP l p] in
theorem loop_conj {u v : (colorChart w l).tameGroup p}
    (m : u ∈ (colorChart w l).tameMap p '' (colorChart w l).loops ⊤)
    (t : IsConj u v) : v ∈ (colorChart w l).tameMap p '' (colorChart w l).loops ⊤ := by
  let X := colorChart w l
  obtain ⟨x,⟨b,h,_,e⟩,rfl⟩ := m
  obtain ⟨a,rfl⟩ := isConj_iff.mp t
  obtain ⟨z,rfl⟩ := X.tame_onto p a
  obtain ⟨g,eq⟩ := X.onto (X.i z)
  refine ⟨z*x*z⁻¹,⟨_,curve_conj h g,Subgroup.mem_top _,?_⟩,by rw [map_mul,map_mul,map_inv]⟩
  change X.π (g*b*g⁻¹) = X.i (z*x*z⁻¹)
  rw [map_mul,map_mul,map_inv,eq,e,map_mul X.i,map_mul X.i,map_inv]

theorem MarkedLevels.cyclotomic (r : MarkedLevels (M.independent Y) hn (tameDeck M Y p) q)
    (count : n ≤ Nat.card l) (v : OpenChart.Pulls T (colorChart w l) φ) (z : Shape 𝕜 Z c d)
    (rat : ∀ b, frobeniusEquiv 𝕜 p (c b) = c b)
    {g : Gal(K/(M.field Y hn))} (m : Above (⊤ : IntermediateField 𝕜 K) i Z c g) :
    let x := tameDeck M Y p (ordered (M.independent Y) hn g (colorPerm w))
    IsConj (x^p) (φ x) := by
  have := M.algebraic Y hn
  obtain ⟨F,u,t⟩ := ordered_step M Y T count hn v
  obtain ⟨a,e⟩ := u.conjugated g
  refine IsConj.trans (profinite_conj ?_) (t g a e)
  intro N
  rw [map_pow]
  exact u.conjugate_power e z rat m (r N)

omit [IsAlgClosed K] [Fact p.Prime] [CharP l p] [Finite l] in
theorem numbered_invariant (f : 𝕜 ≃+* 𝕜) (s : Equiv.Perm (Fin n)) (S : Set (Fin n))
    (b : Form n) : f (terms S (numbered 𝕜 s) 1 b) = terms S (numbered 𝕜 s) 1 b := by
  rcases b with _|(_|⟨⟨i,j⟩,ne⟩)
  · exact map_one _
  · exact map_one _
  by_cases m : i ∈ S <;> by_cases t : j ∈ S <;> simp [terms,edgeTerm,m,t,numbered]

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
