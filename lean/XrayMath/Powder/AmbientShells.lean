import XrayMath.Powder.EisensteinRegular
import XrayMath.Powder.ShellCertificate

namespace XrayMath.Powder

/-- A witness can enter the ambient form at multiplier k and leave a
possibly different integral class at scale d. Compare both sides with a
fixed ambient spectrum. -/
theorem ambient_scale_iff (P : ℤ → Prop) (q : ℤ → ℤ → ℤ → ℤ) (k d c M : ℕ)
    (swap : ∀ a b : ℕ, a%M=c%M → b%M=c%M → ∀ n : ℤ, P (a*n) ↔ P (b*n))
    (hk : k%M=c%M) (hd : (c*d)%M=c%M)
    (embed : ∀ n : ℤ, Represents q n → P (k*n)) (m : ℤ)
    (lower : P (k*m) → Represents q (d*m)) :
    Represents q (d*m) ↔ P (c*(d*m)) := by
  constructor
  · exact fun h => (swap k c hk rfl _).mp (embed _ h)
  · intro h
    apply lower
    apply (swap (c*d) k hd hk m).mp
    simpa only [Nat.cast_mul,mul_assoc] using h

theorem eisenstein_eval : (ShellCertificate.Form.eval ⟨1,1,1,0,0,-1⟩ :
    ℤ → ℤ → ℤ → ℤ) = eisensteinTernary := by
  funext x y z
  unfold ShellCertificate.Form.eval eisensteinTernary
  ring

end XrayMath.Powder
