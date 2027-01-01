module
public import LeanGCT.Loops

/-! Written by experiments/zoo/ring_certificates.py. Lean's kernel evaluates every check. -/
@[expose] public section
namespace LeanGCT.Wide.Rings

theorem w24_128 : check 24 16 40 128 = true := by decide +kernel
theorem w24_129 : check 24 16 40 129 = true := by decide +kernel
theorem w24_130 : check 24 16 40 130 = true := by decide +kernel
theorem w24_131 : check 24 16 40 131 = true := by decide +kernel
theorem w24_132 : check 24 16 40 132 = true := by decide +kernel
theorem w24_133 : check 24 16 40 133 = true := by decide +kernel
theorem w24_134 : check 24 16 40 134 = true := by decide +kernel
theorem w24_135 : check 24 16 40 135 = true := by decide +kernel
theorem w24_136 : check 24 16 40 136 = true := by decide +kernel
theorem w24_137 : check 24 16 40 137 = true := by decide +kernel
theorem w24_138 : check 24 16 40 138 = true := by decide +kernel
theorem w24_139 : check 24 16 40 139 = true := by decide +kernel
theorem w24_140 : check 24 16 40 140 = true := by decide +kernel
theorem w24_141 : check 24 16 40 141 = true := by decide +kernel
theorem w24_142 : check 24 16 40 142 = true := by decide +kernel
theorem w24_143 : check 24 16 40 143 = true := by decide +kernel
theorem w24_144 : check 24 16 40 144 = true := by decide +kernel
theorem w24_145 : check 24 16 40 145 = true := by decide +kernel
theorem w24_146 : check 24 16 40 146 = true := by decide +kernel
theorem w24_147 : check 24 16 40 147 = true := by decide +kernel
theorem w24_148 : check 24 16 40 148 = true := by decide +kernel
theorem w24_149 : check 24 16 40 149 = true := by decide +kernel
theorem w24_150 : check 24 16 40 150 = true := by decide +kernel
theorem w24_151 : check 24 16 40 151 = true := by decide +kernel
theorem w24_152 : check 24 16 40 152 = true := by decide +kernel
theorem w24_153 : check 24 16 40 153 = true := by decide +kernel
theorem w24_154 : check 24 16 40 154 = true := by decide +kernel
theorem w24_155 : check 24 16 40 155 = true := by decide +kernel
theorem w24_156 : check 24 16 40 156 = true := by decide +kernel
theorem w24_157 : check 24 16 40 157 = true := by decide +kernel
theorem w24_158 : check 24 16 40 158 = true := by decide +kernel
theorem w24_159 : check 24 16 40 159 = true := by decide +kernel
theorem w24_from128 : Between (fun c => check 24 16 40 c = true) 128 160 :=
  ((((((((((((((((((((((((((((((((Between.nil _ 128).snoc w24_128).snoc w24_129).snoc w24_130).snoc w24_131).snoc w24_132).snoc w24_133).snoc w24_134).snoc w24_135).snoc w24_136).snoc w24_137).snoc w24_138).snoc w24_139).snoc w24_140).snoc w24_141).snoc w24_142).snoc w24_143).snoc w24_144).snoc w24_145).snoc w24_146).snoc w24_147).snoc w24_148).snoc w24_149).snoc w24_150).snoc w24_151).snoc w24_152).snoc w24_153).snoc w24_154).snoc w24_155).snoc w24_156).snoc w24_157).snoc w24_158).snoc w24_159

end LeanGCT.Wide.Rings
