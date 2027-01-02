module

public import PhysicsCAS.PulseFocus

/-! A transfer matrix acts on every ray with arbitrary initial position
and velocity. The property composes over adjacent intervals. -/
@[expose] public section
noncomputable section
namespace Pulse
open Set
set_option maxHeartbeats 1800000

variable {p q : ℝ → ℝ} {T a b : ℝ} {A B : Mat}

theorem existsRay (hp : Continuous p) (ht : 0≤T) (r : State) :
    ∃ y, y 0=r ∧ Ray p T y := by
  obtain ⟨u,_,s,h⟩ := rays hp ht r
  refine ⟨u 1,s 1,?_⟩
  simpa only [show scale p 1=p by funext t; simp [scale]]
    using h 1 (right_mem_Icc.mpr zero_le_one)

structure Transfer (p : ℝ → ℝ) (T : ℝ) (A : Mat) : Prop where
  det : A.det=1
  effect : ∀ {y}, Ray p T y → y T=A.run (y 0)

theorem Frame.matrix {u v : ℝ → State} (h : Frame p T u v) (ht : 0≤T) :
    Transfer p T (cols (u T) (v T)) :=
  ⟨h.unit (right_mem_Icc.mpr ht),fun {_} a => h.carry a (right_mem_Icc.mpr ht)⟩

theorem transfer (hp : Continuous p) (ht : 0≤T) : ∃ A, Transfer p T A := by
  obtain ⟨F⟩ := family hp ht
  refine ⟨cols (F.u 1 T) (F.v 1 T),?_⟩
  simpa only [show scale p 1=p by funext t; simp [scale]]
    using (F.frame 1 (right_mem_Icc.mpr zero_le_one)).matrix ht

theorem Transfer.unique (h : Transfer p T A) (g : Transfer p T B)
    (hp : Continuous p) (ht : 0≤T) : A=B := by
  obtain ⟨u,hu,ru⟩ := existsRay hp ht (1,0)
  obtain ⟨v,hv,rv⟩ := existsRay hp ht (0,1)
  have l := (h.effect ru).symm.trans (g.effect ru)
  have r := (h.effect rv).symm.trans (g.effect rv)
  simp [hu,hv,Mat.run] at l r
  exact Mat.ext l.1 r.1 l.2 r.2

theorem Ray.piece {y : ℝ → State} (h : Ray p T y)
    (a0 : 0≤a) (ht : a+b≤T) (eq : ∀ s ∈ Icc 0 b, p (a+s)=q s) :
    Ray q b (fun s => y (a+s)) := by
  have t (s) (hs : s ∈ Icc 0 b) : a+s ∈ Icc 0 T :=
    ⟨add_nonneg a0 hs.1,(add_le_add_right hs.2 a).trans ht⟩
  constructor
  · intro s hs
    simpa only [Function.comp_def,mul_one] using
      (h.pos _ (t s hs)).comp s ((hasDerivAt_id' s).const_add a)
  · intro s hs
    simpa only [Function.comp_def,mul_one,eq s hs] using
      (h.vel _ (t s hs)).comp s ((hasDerivAt_id' s).const_add a)

theorem Mat.compose (A B : Mat) (x : State) :
    (A.mul B).run x=A.run (B.run x) := by
  apply Prod.ext <;> simp only [run,mul] <;> ring

theorem Mat.det_mul (A B : Mat) : (A.mul B).det=A.det*B.det := by
  simp only [mul,det]
  ring

theorem Mat.cyclic (A B : Mat) : (A.mul B).tr=(B.mul A).tr := by
  simp only [mul,tr]
  ring

theorem Transfer.join {r : ℝ → ℝ} (h : Transfer p a A) (g : Transfer q b B)
    (ha : 0≤a) (hb : 0≤b)
    (l : ∀ s ∈ Icc 0 a, r s=p s) (u : ∀ s ∈ Icc 0 b, r (a+s)=q s) :
    Transfer r (a+b) (B.mul A) := by
  refine ⟨by rw [Mat.det_mul,h.det,g.det,mul_one],?_⟩
  intro y hy
  have v : Ray p a y := by
    simpa only [zero_add] using hy.piece (a:=0) (q:=p) (b:=a) le_rfl
      (by linarith) (fun s hs => by simpa only [zero_add] using l s hs)
  have w := g.effect (hy.piece ha le_rfl u)
  rw [add_zero,h.effect v] at w
  rw [Mat.compose]
  exact w

/-- Force any prescribed trace in [-2,2) by changing only a positive
overall multiplier. The profile may have either sign elsewhere. -/
theorem shoot (hp : Continuous p) (ha : 0<a) (hab : a<b) (hb : b≤T)
    {k : ℝ} (hk : 0<k) (bound : ∀ s ∈ Icc a b, k≤p s)
    {target : ℝ} (l : -2≤target) (r : target<2) :
    ∃ z, 0<z ∧ z≤12/((b-a)^2*k) ∧ ∃ M, Transfer (scale p z) T M ∧ M.tr=target := by
  let c := 12/((b-a)^2*k)
  have ab := sub_pos.mpr hab
  have hc : 0<c := by unfold c; positivity
  have t : 0≤T := (ha.trans hab).le.trans hb
  obtain ⟨F⟩ := family (show Continuous (scale p c) by unfold scale; fun_prop) t
  have test : Strong (scale p c) T a b := by
    refine ⟨ha,hab,hb,?_⟩
    intro s hs
    have e : 12=(b-a)^2*(c*k) := by unfold c; field_simp
    exact e.le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (bound s hs) hc.le) (sq_nonneg _))
  obtain ⟨x,hx,u⟩ := F.band test l r
  refine ⟨x*c,mul_pos hx.1 hc,mul_le_of_le_one_left hc.le hx.2,_,?_,u⟩
  rw [show scale p (x*c)=scale (scale p c) x by funext s; unfold scale; ring]
  exact (F.frame x (Ioc_subset_Icc_self hx)).matrix t

end Pulse
