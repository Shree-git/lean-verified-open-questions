import Lemmas.BRoute

namespace GaussVanishing.BData
variable (B : BData)
abbrev n := B.p^(B.e-1)*B.r^(B.f-1)
abbrev M := 2^(B.s-1)
abbrev H := B.M*B.n
abbrev N := 2*B.p*B.r

theorem m_eq (hs : 1 ≤ B.s) : B.m = 2*B.M := by
  unfold m M; rw [← pow_succ',Nat.sub_add_cancel hs]

theorem P_eq : B.P = B.p^(B.e-1)*B.p := by
  rw [← pow_succ,Nat.sub_add_cancel B.he]

theorem R_eq : B.R = B.r^(B.f-1)*B.r := by
  rw [← pow_succ,Nat.sub_add_cancel B.hf]

theorem PR_eq : B.P*B.R=B.n*(B.p*B.r) := by rw [B.P_eq,B.R_eq]; unfold n;ring

theorem W_eq (hs : 1 ≤ B.s) : B.W=B.H*B.N := by
  change B.m*B.R*B.P=B.H*B.N
  rw [B.m_eq hs,mul_assoc,mul_comm B.R,B.PR_eq];unfold H N;ring

theorem regular (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (h : p^(e-1) ∣ B.n)
    (x i : ℤ) (hi : IsCoprime (2*i+1) (B.n:ℤ))
    (hx : (B.n:ℤ) ∣ (2*x-B.d)-(2*i+1)) : e=1 ∨ ¬(p:ℤ) ∣ 2*x-B.d := by
  by_cases he' : e=1
  · exact Or.inl he'
  right
  intro hd
  have hn : (p:ℤ) ∣ (B.n:ℤ) := by
    exact_mod_cast (dvd_pow_self p (by omega : e-1 ≠ 0)).trans h
  have h' : (p:ℤ) ∣ 2*i+1 := by simpa using dvd_sub hd (hn.trans hx)
  obtain ⟨a,b,hb⟩ := hi
  have h1 : (p:ℤ) ∣ 1 := by
    rw [← hb];exact dvd_add (dvd_mul_of_dvd_right h' a) (dvd_mul_of_dvd_right hn b)
  exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast h1))

theorem law (hs : 1 ≤ B.s) (a v : ℤ) (l : ℕ) (hd : dcentre a (B.H*l)-B.d=B.H*v) :
    routeLaw B.m B.P B.R B.n B.p a B.d B.H B.C := by
  intro i hi t X y Y X' y' Y' F G
  have hn : (B.n:ℤ) ∣ B.H := by exact_mod_cast dvd_mul_left _ _
  have hg (z : ℤ) : B.good (a+i+B.H*z) := by
    have he : (B.n:ℤ) ∣ (2*(a+i+B.H*z)-B.d)-(2*i+1) := by
      unfold dcentre at hd
      rw [Nat.cast_mul] at hd
      rw [show 2*(a+i+B.H*z)-B.d-(2*i+1)=(B.H:ℤ)*(2*z+v-l) by linear_combination hd]
      exact dvd_mul_of_dvd_left hn _
    exact ⟨B.regular _ _ B.hp B.he (dvd_mul_right _ _) _ i hi he,
           B.regular _ _ B.hr B.hf (dvd_mul_left _ _) _ i hi he⟩
  refine B.face_shift _ _ _ _ _ _ _ _ F G (hg _) (hg _) ?_ ?_ ?_ <;>
    rw [show a+i+B.H*(t+2*B.p)-(a+i+B.H*t)=(B.H:ℤ)*(2*B.p) by ring]
  · rw [B.m_eq hs,Nat.cast_mul,Nat.cast_ofNat,show (B.H:ℤ)*(2*B.p)=2*(B.H:ℤ)*B.p by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _)
      (by exact_mod_cast (dvd_mul_right B.M B.n) : (B.M:ℤ) ∣ (B.H:ℤ))) _
  · rw [B.P_eq,Nat.cast_mul,show (B.H:ℤ)*(2*B.p)=((B.H:ℤ)*2)*B.p by ring]
    exact mul_dvd_mul (dvd_mul_of_dvd_left
      ((show ((B.p^(B.e-1):ℕ):ℤ) ∣ (B.n:ℤ) by exact_mod_cast dvd_mul_right _ _).trans hn) _) (dvd_refl _)
  · exact dvd_mul_of_dvd_left ((show (B.r:ℤ)^(B.f-1) ∣ (B.n:ℤ) by
      exact_mod_cast dvd_mul_left _ _).trans hn) _

theorem conclude (hs : 1 ≤ B.s) (a : ℤ) (L : ℕ) (hS : B.S = interval a L)
    (hL : ((B.W/B.p:ℕ):ℤ) ∣ L) (hδ : ((B.W/B.r:ℕ):ℤ) ∣ dcentre a L-B.d) :
    (B.W:ℤ) ∣ L ∨ (B.W:ℤ) ∣ dcentre a L-B.d := by
  have ep : B.W/B.p=B.H*(2*B.r) := by
    rw [B.W_eq hs,show B.H*B.N=B.H*(2*B.r)*B.p by unfold N;ring,Nat.mul_div_cancel _ B.hp.pos]
  have er : B.W/B.r=B.H*(2*B.p) := by
    rw [B.W_eq hs,show B.H*B.N=B.H*(2*B.p)*B.r by unfold N;ring,Nat.mul_div_cancel _ B.hr.pos]
  rw [ep,Int.natCast_dvd_natCast] at hL
  rw [er,Nat.cast_mul B.H,Nat.cast_mul 2 B.p,Nat.cast_ofNat] at hδ
  obtain ⟨l,rfl⟩ := (dvd_mul_right _ _).trans hL
  obtain ⟨v,hv⟩ := (dvd_mul_right _ _).trans hδ
  have hHp : 0 < B.H := Nat.mul_pos (by unfold M;positivity)
    (Nat.mul_pos (pow_pos B.hp.pos _) (pow_pos B.hr.pos _))
  have hHp' : (B.H:ℤ) ≠ 0 := by omega
  have hlr : 2*B.r ∣ l := (Nat.mul_dvd_mul_iff_left hHp).mp hL
  rw [hv] at hδ
  have hvp := (mul_dvd_mul_iff_left hHp').mp hδ
  rw [B.W_eq hs,Nat.cast_mul B.H B.N,Nat.cast_mul B.H l,hv,mul_dvd_mul_iff_left hHp',mul_dvd_mul_iff_left hHp']
  by_contra! h
  have on : Odd B.n := B.op.pow.mul B.or'.pow
  have cm : Nat.Coprime B.M B.n := (Nat.coprime_two_left.mpr on).pow_left _
  have cp : Nat.Coprime B.p (2*B.r) := by
    apply (Nat.coprime_two_right.mpr B.op).mul_right
    exact (B.cp.symm.of_dvd_left (dvd_pow_self B.p (Nat.ne_of_gt B.he))).of_dvd_right
      (dvd_mul_of_dvd_right (dvd_pow_self B.r (Nat.ne_of_gt B.hf)) _)
  have c₁ : Nat.Coprime (2*B.M) (B.n*(B.p*B.r)) :=
    (B.m_eq hs) ▸ (show Nat.Coprime B.m (B.n*(B.p*B.r)) by
      rw [← B.PR_eq];exact (B.cp.of_dvd_left (dvd_mul_right _ _)).mul_right B.cr)
  have hM : (B.M:ℤ)=1 ∨ Even (B.M:ℤ) := by
    by_cases he : B.s=1
    · left; simp [M,he]
    right
    exact_mod_cast (show Even B.M from even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : B.s-1 ≠ 0)))
  have hP : B.P ∣ B.H*B.p := by
    rw [B.P_eq]
    exact mul_dvd_mul ((dvd_mul_right _ _).trans (dvd_mul_left _ _)) (dvd_refl _)
  have hR : B.R ∣ B.H*B.r := by
    rw [B.R_eq]
    exact mul_dvd_mul ((dvd_mul_left _ _).trans (dvd_mul_left _ _)) (dvd_refl _)
  have law' := B.law hs a v l hv
  unfold C at law'
  rw [hS,B.W_eq hs,B.m_eq hs,Nat.cast_mul,Nat.cast_ofNat] at law'
  refine b_route B.M B.n B.p B.r B.P B.R a B.d v B.H B.N l
    (by exact_mod_cast (show 0 < B.M by unfold M;positivity))
    (by obtain ⟨w,hw⟩ := on;omega)
    (by exact_mod_cast B.hp.odd_iff.mp B.op) (by exact_mod_cast B.hr.odd_iff.mp B.or')
    hM (by exact_mod_cast on) ?_ ?_ ?_ ?_ (by exact_mod_cast hP) (by exact_mod_cast hR)
    (by exact_mod_cast B.PR_eq) (by unfold H;push_cast;rfl) (by unfold N;push_cast;rfl)
    ((even_two.mul_right B.p).mul_right B.r) h.1 h.2 (by exact_mod_cast hlr) hvp hv law'
  · rw [Int.isCoprime_iff_nat_coprime];simpa
  · rw [Int.isCoprime_iff_nat_coprime];simpa [Int.natAbs_mul] using c₁
  · rw [Int.isCoprime_iff_nat_coprime]
    have hh : Nat.Coprime B.P (2*B.M*B.R) := by rw [← B.m_eq hs];exact B.cp.symm
    simpa [Int.natAbs_mul] using hh
  · rw [Int.isCoprime_iff_nat_coprime];simpa [Int.natAbs_mul] using cp

end GaussVanishing.BData
