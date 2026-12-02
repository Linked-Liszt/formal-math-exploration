"""Emit the three cyclic assignments. Each row maps corner indices to light indices."""

for shift in range(3):
    row = [(corner + shift) % 3 for corner in range(3)]
    print(*row)
