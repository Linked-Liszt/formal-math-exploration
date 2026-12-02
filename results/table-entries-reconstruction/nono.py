from replay import row

published = [1,4,14,52,210,816,3206,12536,48962,191226,746456,2913544,
             11371040,44376798,173181564,675834086,2637392942,10292179494,
             40164144690,156736057740,611644171812,2386868430698,9314465669046]
for n in range(24):
    result = row("nonograms",(n,))
    if n<len(published):
        assert result[0]==published[n], (n,result)
    print(n,*result,flush=True)
