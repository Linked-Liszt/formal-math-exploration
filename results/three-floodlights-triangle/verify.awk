# Independent replay by counting coefficients in the summed inequalities.
# rowUse[k,j] multiplies log(sin(a_j)) in row k.
# term[i,j] multiplies log(sin(A_i-a_j)) after adding all rows.
NF != 3 || NR > 3 { bad = 1; next }
{
    for (i = 1; i <= 3; i++) {
        if ($i !~ /^[012]$/) { bad = 1; continue }
        rowUse[NR,$i]++
        term[i,$i]++
    }
}
END {
    for (i = 1; i <= 3; i++)
        for (j = 0; j <= 2; j++)
            if (term[i,j] != 1 || rowUse[i,j] != 1) bad = 1
    if (NR != 3 || bad) { print "Invalid coefficient table."; exit 1 }
    print "Verified all coefficients in the three-row Jensen sum."
}
